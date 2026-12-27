import NumericInput
import FiniteWidthWitness

/- Deterministic line protocol for pressure corrections and the six-output precision test.
The pure rational core has separate correctness proofs. Parsing is a host-side boundary. -/
open Kasumi.Buried.Moment.Higher
open Transfer Transfer.Compact.Packet Optic
open FiniteWidth
open Kasumi.NumericInput (rational)

def frac (x : ℚ) := toString x.num ++ "/" ++ toString x.den

def report (mode : String) (N : ℕ) (d : ℚ) (xs : List ℚ) : String := Id.run do
  if N<2 || d≤0 || d≥1 then return "domain"
  let n := N-1
  if mode="probe" then
    return String.intercalate " " ["ok",toString (eligibleQ n d),frac (chi n (ratio d)),
      frac (amount n d)]
  if mode="design" then
    if !eligibleQ n d then return "outside"
    let a := (termsQ n d).get
    let cs := (List.range (N+1)).map fun i => frac (a i)
    return String.intercalate " " ("ok"::frac (amount n d)::cs)
  if xs.length != 3*N-2 then return "malformed"
  let Y := xs.take N
  let P := ((N:ℚ)::((xs.drop N).take n)).toArray
  let E := ((0:ℚ)::(xs.drop (N+n))).toArray
  if Y.any (fun y => y<0 || 1<y) || E.any (fun e => e<0) then return "domain"
  if !eligibleQ n d then return "outside"
  let z := convertQ n d Y (fun i => P[i]?.getD 0) (fun i => E[i]?.getD 0)
  let a := N*amount n d
  return String.intercalate " " ["ok",frac z.1,frac z.2,frac a,frac (z.2-a)]

def advise (mode : String) (I : Input 0) (x : ℚ) : String := Id.run do
  if mode="fraction" && (x≤0 || x≥1) then return "domain"
  let R := if mode="fraction" then need I x else x
  if hv : valid I R=true then
    let j := exponent I R hv
    let d := quantum j
    let proof := if strong I R hv then "minimum" else "restricted"
    return String.intercalate " " ["ok",frac R,toString j,frac d,frac (amount (I.n+1) d),proof]
  else return "domain"

def parse (tokens : List String) : Option String := do
  let mode::s::tail := tokens | none
  let N ← Kasumi.NumericInput.nat? s
  let xs ← tail.mapM rational
  if N<2 then return "domain"
  match mode,xs with
  | "probe",[d] | "design",[d] | "read",d::_ =>
    return report mode N d (xs.drop 1)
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
