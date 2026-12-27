import NumericInput
import BoxPowerPilot

/- Interval pressure observations. Every numeric input is an integer or an exact fraction. -/
open Kasumi.PressureBox
open Kasumi.BuriedFV (QInput QTerms qDepth validInput)
open Kasumi.NumericInput (nat? rational)

def rat (x : ℚ) := toString x.num ++ "/" ++ toString x.den

def spans : List String → Option (List (Span ℚ))
  | [] => some []
  | l::u::xs => do return ⟨← rational l,← rational u⟩::(← spans xs)
  | _ => none

def triples (o : Output) : List ℚ :=
  [o.limits.load.lo,o.limits.load.hi,o.limits.heat.lo,o.limits.heat.hi,o.limits.work.lo,o.limits.work.hi,
    o.separate,o.radius,o.load,o.heat,o.work]

def terms (u : QTerms) : List ℚ :=
  [u.compression,u.shock,u.friction,u.space,u.time,u.iterate]

def fields (q : QInput) (a b : ℚ) (w : Receipt) : List String :=
  let e := combinedRange q a b
  [toString w.order] ++ ([w.exactRisk,w.loadRisk,w.solver,w.shift,w.bound] ++ terms w.estimate ++
    [e.lo,e.hi,w.interval.lower,w.interval.upper,w.interval.implicitHeat,w.interval.predictorHeat]).map rat

def process (mode : String) (l v a b tol : ℚ) (k : ℕ) (H : List ℚ) (P : List (Span ℚ)) : String := Id.run do
  if P.isEmpty || a>b || tol<0 || P.any (fun I => decide (I.lo≤1 ∨ I.hi<I.lo)) then return "domain"
  let q : QInput := ⟨l,v,H,P.length⟩
  if mode != "box" && (!validInput q || P.any (fun I => decide (I.lo<l ∨ v<I.hi))) then return "domain"
  let a' := max a (base P)
  let b' := min b (top P)
  if a'>b' then return "empty"
  if !ready P a' b' then return "unordered"
  let o := Kasumi.PressureBox.run P a' b'
  let summary := (triples o).map rat
  if mode="box" then return String.intercalate " " ("exact"::summary)
  if !permitted q P a' b' then return "domain"
  let w? := if mode="order" then some (issue q a' b' o k) else
    if mode="scan" then selectReceipt q P a' b' tol else shortReceipt q P a' b' tol
  match w? with
  | none => return String.intercalate " " ("symbolic"::summary)
  | some w =>
    let label := if w.exactRisk=w.bound then "optimal" else "bounded"
    return String.intercalate " " ([label] ++ summary ++ fields q a' b' w)

def parse : List String → Option (Unit → String)
  | "box"::a::b::xs => do
    let lo ← rational a
    let hi ← rational b
    let p ← spans xs
    return fun _ => process "box" 0 0 lo hi 0 0 [] p
  | mode::l::v::a::b::arg::n::xs => do
    guard (mode="auto" ∨ mode="scan" ∨ mode="order")
    let count ← nat? n
    guard (count≤xs.length)
    let lo ← rational l
    let hi ← rational v
    let low ← rational a
    let high ← rational b
    let tol ← if mode="auto" ∨ mode="scan" then rational arg else some 0
    let k ← if mode="order" then nat? arg else some 0
    let steps ← (xs.take count).mapM rational
    let boxes ← spans (xs.drop count)
    return fun _ => process mode lo hi low high tol k steps boxes
  | _ => none

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let name::words := (line.trim.splitOn " ").filter (fun w => !w.isEmpty) | continue
    match parse words with
    | none => stdout.putStrLn (name ++ " malformed 0")
    | some job =>
      let a ← IO.monoNanosNow
      let answer := job ()
      let b ← IO.monoNanosNow
      stdout.putStrLn (name ++ " " ++ answer ++ " " ++ toString (b-a))
    stdout.flush
