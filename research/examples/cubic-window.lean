import NumericInput
import CubicWindowOptimal

/- The pure rational tests and estimators have separate Lean theorems.
This file only supplies an input and output interface. -/
open Kasumi.Buried.Moment.Higher
open Optic Transfer Transfer.Compact.Packet
open FiniteWidth.CubicWindow
open Kasumi.NumericInput (rational)

def frac (x : ℚ) := toString x.num ++ "/" ++ toString x.den
def ok (xs : List ℚ) := String.intercalate " " ("ok"::xs.map frac)

def readWindow (mode : Bool) (d B : ℚ) (m : ℕ) (xs : List ℚ) : String := Id.run do
  if d≤0 || m=0 then return "domain"
  if xs.length != m+4 then return "malformed"
  let Y := xs.take m
  let [h₁,h₂,e₁,e₂] := xs.drop m | return "malformed"
  if Y.any (fun y => y<0 || y>1) || e₁<0 || e₂<0 then return "domain"
  if !accepts mode d B then return "infeasible"
  let P := fun i : ℕ => if i=1 then h₁ else if i=2 then h₂ else (m:ℚ)
  let Q := fun i : ℕ => if i=1 then e₁ else if i=2 then e₂ else (0:ℚ)
  let z := reportQ mode d B Y P Q
  return ok [z.1,z.2,m*B,z.2-m*B]

def plan (mode : Bool) (B : ℚ) (R : Option ℚ) : String := Id.run do
  if hb : 0<B then
    let j := exponent mode B hb
    let data := [toString j,frac (quantum j),frac B,"minimum"]
    let header := "ok" :: R.toList.map frac
    return String.intercalate " " (header++data)
  else return "domain"

def parse (tokens : List String) : Option String := do
  let cmd::name::tail := tokens | none
  let mode ← match name with
    | "direct" => some false
    | "response" => some true
    | _ => none
  if cmd="bracket" then
    let [s,k] := tail | none
    let d ← rational s
    let j ← Kasumi.NumericInput.nat? k
    if d≤0 then return "domain"
    let b := bracket mode d j
    return ok [b.1,b.2,b.2-b.1]
  if cmd="read" then
    let s::t::m::rest := tail | none
    return readWindow mode (← rational s) (← rational t) (← Kasumi.NumericInput.nat? m)
      (← rest.mapM rational)
  let xs ← tail.mapM rational
  match cmd,xs with
  | "probe",[d,B] =>
    if d≤0 then return "domain"
    return "ok " ++ toString (accepts mode d B)
  | "design",[d,B] =>
    if d≤0 then return "domain"
    if !accepts mode d B then return "infeasible"
    let D := tune mode d B
    return ok [D,0,3/4-D,-3/2,1]
  | "single",[d,B,v] =>
    if d≤0 || v<0 || v>1 then return "domain"
    if !accepts mode d B then return "infeasible"
    return ok [FiniteWidth.leftEnd d v,FiniteWidth.rightEnd d v,raw mode d B v]
  | "budget",[B] => return plan mode B none
  | "fraction",[lo,hi,t,x] =>
    let I : Input 0 := ⟨1,lo,hi,t,fun i => Fin.elim0 i⟩
    if !I.ok || t≤0 || x≤0 || x≥1 then return "domain"
    return plan mode (target x) (some (need I x))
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
