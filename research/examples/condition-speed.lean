import ConditionCompress
import NumericInput
import ConditionStream
import ConditionSynthesize
import ConditionPolyTargets

/- Text I/O around the verified posterior. Fields separated by spaces.
   id prefix N lo hi s t eta steps dt... M0...M(N-1) k o time reading error ...
   id direct N lo hi s t eta steps dt... M0...M(N-1) MN epsilon k o time reading error ...
   Use wide / wideDirect for arbitrary rational origins.
   Use mix / mixDirect for polynomial constraints, each center error RPN .
   Append ? R1 R2 ... for exact threshold decisions or ! R for strict synthesis.
   Use pick / pickDirect for two original sensors, without threshold queries.
   Accepted if every sensor has k<2N, N=2, even k−N or an exterior origin.
   An empty device list is permitted. -/
open Kasumi.PressureScan Kasumi.Condition

def readQ (s : String) : Option ℚ := Kasumi.NumericInput.rational s

def readDevices : List String → Option (List Device)
  | [] => some []
  | k::o::time::center::error::fields => do
    return ⟨← Kasumi.NumericInput.nat? k,← readQ o,← readQ time,← readQ center,← readQ error⟩ :: (← readDevices fields)
  | _ => none

def readToken (stack : List ReadExpr) (s : String) : Option (List ReadExpr) := do
  if s=="+" || s=="*" then
    let y::x::xs := stack | none
    return (if s=="+" then ReadExpr.add x y else ReadExpr.mul x y)::xs
  match s.splitOn "@" with
  | [q] => return .scalar (← readQ q)::stack
  | [k,o,t] => return .moment (← Kasumi.NumericInput.nat? k) (← readQ o) (← readQ t)::stack
  | _ => none

def readConstraints (tokens : List String) : Option (List Constraint) := do
  let mut chunk : List String := []
  let mut result : List Constraint := []
  for t in tokens do
    if t=="." then
      let c::e::expr := chunk.reverse | none
      let [v] ← expr.foldlM readToken [] | none
      result := ⟨v,← readQ c,← readQ e⟩ :: result
      chunk := []
    else
      chunk := t::chunk
  if !chunk.isEmpty then none else return result.reverse

def readInput (fields : List String) : Option (Data × List String × List ℚ × ℚ) := do
  let mode::N::lo::hi::s::t::η::steps::fields := fields | none
  let n ← Kasumi.NumericInput.nat? N
  let d ← Kasumi.NumericInput.nat? steps
  if mode ≠ "prefix" && mode ≠ "direct" then none else
    if fields.length < d+n then none else
    let times ← (fields.take d).mapM readQ
    let scans ← ((fields.drop d).take n).mapM readQ
    let values := scans.toArray
    let rest := fields.drop (d+n)
    let base : Data := ⟨n,← readQ lo,← readQ hi,← readQ s,← readQ t,0,
      fun i => values[i]?.getD 0⟩
    if mode="prefix" then
      return (plain base,rest,times,← readQ η)
    else
      let last::width::devices := rest | none
      let row := (scans ++ [← readQ last]).toArray
      return ({base with ε:=← readQ width,raw:=fun i => row[i]?.getD 0},
        devices,times,← readQ η)

def printQ (q : ℚ) : String := toString q.num ++ "/" ++ toString q.den


def reportSelection (quick : Bool) (o : Data) (P : List Device) (grid : List ℚ) (η : ℚ) : String :=
  let chosen := if quick then selectDevices o P grid η else pickDevices o P grid η
  match chosen with
  | none => "domain"
  | some Z =>
    String.intercalate " " (["picked",toString Z.length] ++
      Z.flatMap fun f => toString f.degree::[f.origin,f.time,f.center,f.error].map printQ)

def main : IO Unit := do
  let input ← IO.getStdin
  let out ← IO.getStdout
  let sink ← IO.mkRef ""
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let method::name::fields := line.trim.splitOn " " | throw (IO.userError "no method")
    let some (o,ds,grid,η) := readInput fields | throw (IO.userError "bad header")
    let some P := readDevices ds | throw (IO.userError "bad devices")
    let quick := method=="half"
    let start ← IO.monoNanosNow
    sink.set (reportSelection quick o P grid η)
    let stop ← IO.monoNanosNow
    out.putStrLn (method ++ " " ++ name ++ " " ++ toString (stop-start) ++ " " ++ (← sink.get))
    out.flush
