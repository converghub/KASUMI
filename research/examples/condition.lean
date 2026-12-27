import NumericInput
import ConditionStream
import ConditionSynthesize
import ConditionPolyTargets
import RealCenterDevices

/- Text I/O around the verified posterior. Fields separated by spaces.
   id prefix N lo hi s t eta steps dt... M0...M(N-1) k o time reading error ...
   id direct N lo hi s t eta steps dt... M0...M(N-1) MN epsilon k o time reading error ...
   Use wide / wideDirect for arbitrary rational origins.
   Use mix / mixDirect for polynomial constraints, each center error RPN .
   Append ? R1 R2 ... for exact threshold decisions or ! R for strict synthesis.
   In wide and mix modes, @ R1 R2 ... compares free and realizable radii side by side.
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

def symbol (d : Ordering) : String :=
  match d with | .lt => "LT" | .eq => "EQ" | .gt => "GT"

def printDecision (d : Decision) : String :=
  symbol d.outcome ++ "/" ++ toString d.depth

def summaryLine (name : String) (r : Summary) (extra : List String) : String :=
    let t := r.solution.terms
    let f := r.solution.perTile
    let values := [r.shock.1,r.shock.2,r.heatRadius,r.solution.solverRadius,r.joint,
      t.compression,t.shock,t.friction,t.space,t.time,t.iterate,
      f.lower,f.upper,f.implicitHeat,f.predictorHeat,
      r.products.1,r.products.2,r.finding.window.1,r.finding.window.2]
    String.intercalate " " ([name,"verified",toString r.count,toString r.solution.order] ++
      values.map printQ ++ [toString r.finding.count] ++
      extra)

def outputLine (name : String) (o : Data) (devices : List Device) (steps : List ℚ) (η : ℚ)
    (strict : Bool) (questions : List ℚ) : String :=
  match hr : compute o devices steps η with
  | none => name ++ " domain"
  | some r =>
    if hy : r.finding.yes=true then
      if strict then
        match questions with
        | [R] =>
          match tighten hr hy R with
          | some (δ,w) => summaryLine name w ["strict", printQ δ]
          | none => name ++ " unattainable"
        | _ => name ++ " malformed"
      else
        summaryLine name r (questions.map fun R => printDecision (enquire hr hy R))
    else name ++ " absent " ++ toString r.finding.count

def fullLine {o : Data} {S : List Band} {steps : List ℚ} {η : ℚ} {r : Summary}
    (name : String) (strict centers : Bool) (questions : List ℚ)
    (hr : broadSolve o S steps η=some (some r)) : String :=
  if centers then
    String.intercalate " " ([name,"centers"] ++ questions.map fun R =>
      symbol (askAny hr R).outcome ++ "/" ++ symbol (RealCenter.query hr R))
  else if strict then
    match questions with
    | [R] =>
      match tightenAny hr R with
      | some (δ,w) => summaryLine name w ["strict", printQ δ]
      | none => name ++ " unattainable"
    | _ => name ++ " malformed"
  else
    summaryLine name r (questions.map fun R => printDecision (askAny hr R))

def pickedLine (name : String) (o : Data) (P : List Device) (grid : List ℚ) (η : ℚ) : String :=
  match selectDevices o P grid η with
  | none => name ++ " domain"
  | some Z =>
    String.intercalate " " ([name,"picked",toString Z.length] ++
      Z.flatMap fun f => toString f.degree::[f.origin,f.time,f.center,f.error].map printQ)

def render (name : String) (o : Data) (fields : List String) (steps : List ℚ) (η : ℚ)
    (strict centers wide mix pick : Bool) (questions : List ℚ) : String :=
  if mix then
    match readConstraints fields with
    | none => name ++ " malformed"
    | some J =>
      match hr : polynomialSolve o J steps η with
      | none => name ++ " domain"
      | some none => name ++ " absent"
      | some (some _) => fullLine name strict centers questions (polynomial_checked hr).2
  else
    match readDevices fields with
    | none => name ++ " malformed"
    | some P =>
      if pick then pickedLine name o P steps η
      else if wide then
        match hr : anyOrigin o P steps η with
        | none => name ++ " domain"
        | some none => name ++ " absent"
        | some (some _) => fullLine name strict centers questions (valid_any hr).2
      else outputLine name o P steps η strict questions

def main : IO Unit := do
  let input ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let name::fields := (line.trim.splitOn " ").filter (fun s => !s.isEmpty) | continue
    let before := fields.takeWhile fun s => s != "?" && s != "!" && s != "@"
    let suffix := fields.drop before.length
    let strict := suffix.head? == some "!"
    let centers := suffix.head? == some "@"
    let rest := suffix.drop 1
    let pick := before.head? == some "pick" || before.head? == some "pickDirect"
    let (wide,mix,legal) := match before with
      | "pick"::xs => (false,false,"prefix"::xs)
      | "pickDirect"::xs => (false,false,"direct"::xs)
      | "wide"::xs => (true,false,"prefix"::xs)
      | "wideDirect"::xs => (true,false,"direct"::xs)
      | "mix"::xs => (false,true,"prefix"::xs)
      | "mixDirect"::xs => (false,true,"direct"::xs)
      | _ => (false,false,before)
    match readInput legal, rest.mapM readQ with
    | some (o,devices,steps,η), some thresholds =>
      if (centers && !(wide || mix)) || (pick && !suffix.isEmpty) || (strict && thresholds.length != 1) || (!suffix.isEmpty && thresholds.isEmpty) then
        out.putStrLn (name ++ " malformed")
      else out.putStrLn (render name o devices steps η strict centers wide mix pick thresholds)
    | _, _ => out.putStrLn (name ++ " malformed")
    out.flush
