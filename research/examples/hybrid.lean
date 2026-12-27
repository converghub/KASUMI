import ReviewHybrid
import NumericInput

/- A comparison on the same effective pressure intervals and time schedule.
   All reported energies, including the interval endpoints, are totals. -/
open Kasumi.PressureBox
open Kasumi.BuriedFV (QInput)
open Kasumi.InstrumentReview
open Kasumi.NumericInput (nat? rational)

private def renderRat (x : ℚ) := toString x.num ++ "/" ++ toString x.den

private def intervals : List String → Option (List (Span ℚ))
  | [] => some []
  | l::u::xs => do return ⟨← rational l, ← rational u⟩ :: (← intervals xs)
  | _ => none

private def report (q : QInput) (P : List (Span ℚ)) (a b : ℚ)
    (label : String) (u v : Receipt) : String :=
  let o := Kasumi.PressureBox.run P a b
  let r := if u.order = v.order then v else receipt q P a b u.order
  let y := u.estimate
  let values := [o.load,o.heat,u.exactRisk,u.loadRisk,u.solver,u.shift,u.bound,
    q.count*u.interval.lower,q.count*u.interval.upper,q.count*u.interval.implicitHeat,
    q.count*u.interval.predictorHeat,y.compression,y.shock,y.friction,y.space,y.time,y.iterate,
    r.solver,r.bound,v.solver,v.bound]
  String.intercalate " " ([label,toString u.order,toString v.order] ++ values.map renderRat)

private def evaluate (q : QInput) (P : List (Span ℚ)) (a b eps : ℚ)
    (fixed : Option ℕ) : String :=
  if !permitted q P a b || eps < 0 then "invalid" else
  match fixed with
  | some n =>
    report q P a b "fixed" (hybridAt q P a b n) (receipt q P a b n)
  | none =>
    match hybrid q P a b eps,shortReceipt q P a b eps with
    | none, none => "symbolic"
    | some u, some v => report q P a b "ok" u v
    | _,_ => "inconsistent"

private def dispatch (words : List String) : Option String := do
  let (fixed,raw) := match words with
    | "order"::xs => (true,xs)
    | "auto"::xs => (false,xs)
    | xs => (false,xs)
  let l::h::a::b::arg::count::rest := raw | none
  let k ← nat? count
  guard (k ≤ rest.length)
  let steps ← (rest.take k).mapM rational
  let P ← intervals (rest.drop k)
  let q : QInput := ⟨← rational l,← rational h,steps,P.length⟩
  let lo ← rational a
  let hi ← rational b
  if fixed then
    return evaluate q P lo hi 0 (some (← nat? arg))
  else
    return evaluate q P lo hi (← rational arg) none

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let s ← input.getLine
    if s.isEmpty then break
    let label::words := (s.trim.splitOn " ").filter (fun x => !x.isEmpty) | continue
    output.putStrLn (label ++ " " ++ (dispatch words).getD "malformed")
    output.flush
