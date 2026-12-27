import NumericInput
import MedianExample

/- The arithmetic for the mean and its bound, and the least dyadic exponent,
are proved in the Median modules. This file parses, labels and prints data. -/
open Kasumi.Buried.Moment.Higher
open Optic Transfer Transfer.Compact.Packet
open Kasumi.NumericInput (rational)

def frac (x : ℚ) := toString x.num ++ "/" ++ toString x.den
def ok (xs : List ℚ) := String.intercalate " " ("ok"::xs.map frac)

def branch (d a b v : ℚ) :=
  if 1/4≤d then "plateau"
  else if Median.gradient a b (v+d)≤0 then "upper"
  else if Median.gradient a b (v-d)≤0 then "lower"
  else "center"

def evaluateMedian (d a b v : ℚ) : String := Id.run do
  if d<0 || v< -d || v>1+d || a<0 || 3<a || b<0 || a<b || 3*b<a*a then return "domain"
  let z := Median.recover a b d v
  let r := Median.radius d
  return ok [v,z,r,3*z,3*r] ++ " " ++ branch d a b v

def calibrate (e : ℚ) (R : Option ℚ) : String := Id.run do
  if he : 0<e then
    let j := Median.exponent e he
    let d := quantum j
    let head := "ok" :: R.toList.map frac
    return String.intercalate " " (head++[toString j,frac d,frac e,frac (Median.radius d),"minimum"])
  else return "domain"

def emitPair (d : ℚ) : String := Id.run do
  if d<0 then return "domain"
  let q := Median.reach d
  let x := Median.first q
  let y := Median.second q
  let v := Median.common q
  let s := (x.map (fun t => t^2)).sum
  let f := fun u : List ℚ => (u.map (fun t => t^3)).sum/3
  return ok ([q,x.sum,s,f x,f y]++x++y++v)

def parse (tokens : List String) : Option String := do
  let mode::tail := tokens | none
  let xs ← tail.mapM rational
  match mode,xs with
  | "radius",[d] =>
    if d<0 then return "domain"
    return ok [Median.radius d,3*Median.radius d]
  | "probe",[d,e] =>
    if d<0 then return "domain"
    return "ok " ++ toString (Median.accepts d e) ++ " " ++ frac (Median.radius d)
  | "single",[d,a,b,v] => return evaluateMedian d a b v
  | "read",[d,a,b,x,y,z] =>
    if [x,y,z].any (fun v => v<0 || v>1) then return "domain"
    return evaluateMedian d a b (Median.middle x y z)
  | "witness",[d] => return emitPair d
  | "budget",[e] => return calibrate e none
  | "fraction",[lo,hi,t,x] =>
    let I : Input 0 := ⟨1,lo,hi,t,fun i => Fin.elim0 i⟩
    if !I.ok || t≤0 || x≤0 || x≥1 then return "domain"
    return calibrate (FiniteWidth.CubicWindow.target x) (some (need I x))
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
