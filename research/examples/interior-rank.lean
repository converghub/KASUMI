import NumericInput
import InteriorRankExample

/-! Commands for exact rank selection and certified pairs. Arithmetic stays in ℚ.
The input grammar and text presentation sit outside the mathematical proofs. -/
open Kasumi.InteriorRank
open Kasumi.NumericInput (rational)

def frac (x : ℚ) := toString x.num ++ "/" ++ toString x.den

def selectRanks (q : ℚ) (xs : List ℚ) : String :=
  if xs.length<3 || q<0 || xs.any (fun x => x<0 || x>1) then "domain" else
    let f : Fin xs.length → ℚ := xs.get
    let sorted := ordered f
    let idx := (List.finRange xs.length).filter (keep xs.length q)
    let data := idx.map fun i => toString (i.val+1) ++ "=" ++ frac (sorted i)
    String.intercalate " " (["ok",toString xs.length,toString idx.length] ++ data)

def symbol (o : Ordering) := match o with
  | .lt => "C"
  | .gt => "S"
  | .eq => "?"

def certificate (l u τ q a : ℚ) (xs : List ℚ) : String :=
  let n := xs.length/3
  if xs.length%3 != 0 then "malformed" else
  if n<3 || q<0 || l≤1 || u≤l || τ<0 || 32*(1+(l+3)/(2*(l-1)))*τ>1 then "domain" else
    let arr := xs.toArray
    let B : Bands n := ⟨fun i => arr[3*i.val]!,fun i => arr[3*i.val+1]!,
      fun i => arr[3*i.val+2]!,a⟩
    if !(accepted B) then "invalid" else
      let idx := List.finRange n
      let marks := idx.map (fun i => symbol (mark B q i))
      let allClose := idx.all fun i => i.val==0 || i.val+1==n || mark B q i == .lt
      let scope := if allClose then "raw" else "subset"
      let widths := idx.flatMap fun i => [frac (lowDistance B i),frac (highDistance B i)]
      String.intercalate " " (["ok",toString n,String.join marks,frac (price B l u τ),scope] ++ widths)

def triples (q : ℚ) : String :=
  if q<0 then "domain" else
    let x := min (4*q) (1/2)
    let a := List.ofFn (tripleA x)
    let b := List.ofFn (tripleB x)
    String.intercalate " " ("ok"::(x::(a++b)).map frac)

def parse (tokens : List String) : Option String := do
  let mode::args := tokens | none
  let xs ← args.mapM rational
  match mode,xs with
  | "read",q::row => return selectRanks q row
  | "pair",l::u::t::q::a::row => return certificate l u t q a row
  | "triple",[q] => return triples q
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
