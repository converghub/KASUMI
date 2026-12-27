import RawRankSharp
import NumericInput

/- Intervals are in the pressure-ratio scale, with a history of n values.
   name mode n lo hi s t tolerance m dt... history... low1 high1 ... lowN highN ? targets...
   mode = solve | full | record | span -/
open Kasumi.PressureScan Kasumi.Condition Kasumi.RawRank

def nat (s : String) := Kasumi.NumericInput.nat? s
def rat (s : String) := Kasumi.NumericInput.rational s
def fmt (q : ℚ) := toString q.num ++ "/" ++ toString q.den
def order : Ordering → String
  | .lt => "LT"
  | .gt => "GT"
  | .eq => "EQ"

def pairs : List ℚ → Option (List Span)
  | [] => some []
  | a::b::xs => do return (a,b)::(← pairs xs)
  | _ => none

structure Job where
  mode : String
  o : Data
  grid : List ℚ
  tolerance : ℚ
  spans : List Span
  targets : List ℚ

def parseJob (fields : List String) : Option Job := do
  let mode::n::a::b::s::t::e::m::tail := fields | none
  let N ← nat n
  let M ← nat m
  let args := tail.takeWhile (· != "?")
  let left := tail.drop args.length
  if (left.length == 1 || args.length != M+3*N ||
    !(["solve","full","record","span"].contains mode) ||
    (mode != "solve" && mode != "full" && !left.isEmpty)) then none else
    let values ← args.mapM rat
    let grid := values.take M
    let history := ((values.drop M).take N).toArray
    let windows ← pairs (values.drop (M+N))
    let goals ← (left.drop 1).mapM rat
    return ⟨mode,⟨N,← rat a,← rat b,← rat s,← rat t,0,fun i => history[i]?.getD 0⟩,grid,← rat e,windows,goals⟩

def price (name method : String) (r : Summary) (flags : List String) : String :=
  let t := r.solution.terms
  let q := [r.products.1,r.products.2,r.shock.1,r.shock.2,r.heatRadius,r.solution.solverRadius,
     r.joint,t.compression,t.shock,t.friction,t.space,t.time,t.iterate]
  String.intercalate " " ([name,method,toString r.count,toString r.solution.order] ++ q.map fmt ++ flags)

def saved (r : Kasumi.RawRank.Cut) : List String :=
  [if r.right then "above" else "below",fmt r.level,toString r.cap]

def reply (name : String) (j : Job) : String :=
  let o := j.o
  let B := j.spans
  let g := j.grid
  let η := j.tolerance
  if !input o B g η then name ++ " domain"
  else if j.mode == "record" then
    String.intercalate " " ([name,"record"] ++ (retained o B).flatMap saved)
  else if j.mode == "span" then
    let J := rawSpan o B
    String.intercalate " " [name,"span",fmt J.1,fmt J.2]
  else if j.mode == "full" then
    match hr : broadSolve (plain o) (evidence (plain o) (cuts B)) g η with
    | none => name ++ " domain"
    | some none => name ++ " absent"
    | some (some r) => price name "full" r (j.targets.map fun q => order (askAny hr q).outcome)
  else
    match Kasumi.RawRank.solve o B g η with
    | none => name ++ " domain"
    | some none => name ++ " absent"
    | some (some z) =>
      price name (if z.direct then "direct" else "full") z.data (j.targets.map fun q => order (z.ask q))

def main : IO Unit := do
  let source ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← source.getLine
    if line.isEmpty then break
    let name::fields := (line.trim.splitOn " ").filter (fun s => !s.isEmpty) | continue
    match parseJob fields with
    | none => out.putStrLn (name ++ " malformed")
    | some j => out.putStrLn (reply name j)
    out.flush
