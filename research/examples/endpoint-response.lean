import NumericInput
import FiniteWidthResponseExample

/- Exact centered correction for a bounded raw pressure error, plus a dyadic selector.
The console is an interface to the proved rational core, with external parsing and formatting. -/
open Kasumi.Buried.Moment.Higher
open Transfer Transfer.Compact.Packet Optic FiniteWidth
open Kasumi.NumericInput (rational)

def frac (x : ℚ) := toString x.num ++ "/" ++ toString x.den

def ok (xs : List ℚ) := String.intercalate " " ("ok"::xs.map frac)

def report (mode : String) (N : ℕ) (d : ℚ) (m : ℕ) (xs : List ℚ) : String := Id.run do
  if N<2 || d≤0 || 2*d≥1 then return "domain"
  let n := N-1
  if mode="probe" then
    return String.intercalate " " ["ok",toString (admissibleQ n d),frac (chi n (ratio (2*d))),
      frac (FiniteWidth.radius n d)]
  if mode="design" then
    if !admissibleQ n d then return "outside"
    let c := (termsQ n (2*d)).get
    return ok (FiniteWidth.radius n d::(List.range (N+1)).map c)
  if mode="single" then
    let [y] := xs | return "malformed"
    if y<0 || 1<y then return "domain"
    if !admissibleQ n d then return "outside"
    let z := centeredQ n d [y] (fun _ => 0) (fun _ => 0)
    return ok [leftEnd d y,rightEnd d y,z.1,z.2]
  if m=0 then return "domain"
  if xs.length != m+2*n then return "malformed"
  let Y := xs.take m
  let P := ((m:ℚ)::((xs.drop m).take n)).toArray
  let E := ((0:ℚ)::(xs.drop (m+n))).toArray
  if Y.any (fun y => y<0 || 1<y) || E.any (fun e => e<0) then return "domain"
  if !admissibleQ n d then return "outside"
  let z := centeredQ n d Y (fun i => P[i]?.getD 0) (fun i => E[i]?.getD 0)
  let a := m*FiniteWidth.radius n d
  return ok [z.1,z.2,a,z.2-a]

def advise (mode : String) (I : Input 0) (x : ℚ) : String := Id.run do
  if mode="fraction" && (x≤0 || x≥1) then return "domain"
  let R := if mode="fraction" then need I x else x
  if hv : valid I R=true then
    let j := centeredExponent I R hv
    let d := quantum j
    let w := witnessHalf (I.n+1) j
    let proof := if centeredStrong I R hv then "minimum" else "restricted"
    return String.intercalate " " ["ok",frac R,toString j,frac d,
      frac (FiniteWidth.radius (I.n+1) d),proof,frac w,frac (FiniteWidth.radius (I.n+1) w)]
  else return "domain"

def parse (tokens : List String) : Option String := do
  let mode::s::tail := tokens | none
  let N ← Kasumi.NumericInput.nat? s
  if N<2 then return "domain"
  if mode="read" then
    let q::r::rest := tail | none
    let d ← rational q
    let m ← Kasumi.NumericInput.nat? r
    return report mode N d m (← rest.mapM rational)
  let xs ← tail.mapM rational
  match mode,xs with
  | "probe",[d] | "design",[d] | "single",[d,_] =>
    return report mode N d 0 (xs.drop 1)
  | "fraction",[lo,hi,t,x] | "target",[lo,hi,t,x] =>
    return advise mode ⟨N-2,lo,hi,t,fun i => Fin.elim0 i⟩ x
  | _,_ => none

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let words := (line.trim.splitOn " ").filter fun w => !w.isEmpty
    if words.isEmpty then continue
    output.putStrLn ((parse words).getD "malformed")
    output.flush
