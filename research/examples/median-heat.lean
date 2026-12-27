import NumericInput
import MedianHeatEquality

/- Input and output for the pre-observation six-component design. The pure
comparisons, extrema, enclosures, and dyadic search are proved separately. -/
open Kasumi.Buried.Moment.Higher
open Optic (need quantum)
open Transfer.Compact.Packet (Input)
open Kasumi.NumericInput (rational)

def frac (x : ℚ) := toString x.num ++ "/" ++ toString x.den
def ok (xs : List ℚ) := String.intercalate " " ("ok"::xs.map frac)

def answer (o : Ordering) := match o with
  | .lt => "ok lt true"
  | .eq => "ok eq true"
  | .gt => "ok gt false"

def calibrate (I : Input 0) (hi : I.ok=true) (ht : 0<I.time) (E : ℚ) : String :=
  if he : 0<E then
    let j := MedianHeat.exponent I hi ht E he
    String.intercalate " " ["ok",frac E,toString j,frac (quantum j),"minimum"]
  else "domain"

def enclose (I : Input 0) (d : ℚ) (j : ℕ) : String :=
  if d<0 then "domain" else
    let c := MedianHeat.ratio I.lo I.hi
    let q := Median.reach d
    let z := MedianHeat.locate c q j
    let p := MedianHeat.heatBox I d j
    ok [q,z.1,z.2,p.1,p.2]

def threshold (I : Input 0) (hi : I.ok=true) (E : ℚ) (j : ℕ) : String :=
  if E<0 then "domain" else
    if MedianHeat.pass I hi (1/4) E then "ok all" else
      let p := MedianHeat.widthBox I hi E j
      ok [p.1,p.2,p.2-p.1]

def exhibit (I : Input 0) (d b : ℚ) : String :=
  if d<0 || b<0 || b>1 then "domain" else
    let c := MedianHeat.ratio I.lo I.hi
    let q := Median.reach d
    let X := MedianHeat.high q b
    let Y := MedianHeat.low q b
    let V := MedianHeat.reports q b
    let R := MedianHeat.scaleValue I (MedianHeat.span c q b)
    ok ([q,b,R]++X++Y++V)

def parse (tokens : List String) : Option String := do
  let cmd::l::h::t::tail := tokens | none
  let I : Input 0 := ⟨1,← rational l,← rational h,← rational t,fun i => Fin.elim0 i⟩
  if hi : I.ok=true then
    if ht : 0<I.time then
      match cmd,tail with
      | "risk",[d,n] => return enclose I (← rational d) (← Kasumi.NumericInput.nat? n)
      | "width",[E,n] => return threshold I hi (← rational E) (← Kasumi.NumericInput.nat? n)
      | "budget",[E] => return calibrate I hi ht (← rational E)
      | "fraction",[z] =>
        let x ← rational z
        if x≤0 || x≥1 then return "domain"
        return calibrate I hi ht (need I x)
      | "pair",[d,b] => return exhibit I (← rational d) (← rational b)
      | "probe",[z,r] =>
        let d ← rational z
        let E ← rational r
        if hd : 0≤d then
          if E<0 then return "domain"
          return answer (MedianHeat.verdict I hi d E hd)
        else return "domain"
      | _,_ => none
    else return "domain"
  else return "domain"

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
