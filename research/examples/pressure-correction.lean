import NumericInput
import PressureExactScheduled

/- Transport only. Each row is
   id n m threshold (s0 s1 p) × n (src dst conductance u f) × m.
   An optional first nonblank line @mode --check (or another supported mode)
   permits use through the argument-free example runner. Indices start at zero. Fractions have a positive denominator. -/
open Kasumi.PressureExact

def asQ (s : String) : Option ℚ := Kasumi.NumericInput.rational s

def showQ (v : ℚ) := toString v.num ++ "/" ++ toString v.den

def showTag (s : Ordering) : String :=
  match s with
    | .lt => "lt"
    | .eq => "eq"
    | .gt => "gt"
def showResult (q : ℚ) (z : Report) : String :=
  let label := showTag (Kasumi.PressureExact.sign q z)
  String.intercalate " " ([label,toString z.window.depth] ++
    [z.window.low,z.window.high,z.atParam,lower z,upper z,z.sample.slope].map showQ)

structure Vertex where
  s₀ : ℚ
  s₁ : ℚ
  p : ℚ

structure Face (n : ℕ) where
  src : Fin n
  dst : Fin n
  w : ℚ
  u : ℚ
  f : ℚ

def parseVertex (s : Array String) (i : ℕ) : Option Vertex := do
  return ⟨← asQ (← s[3*i]?),← asQ (← s[3*i+1]?),← asQ (← s[3*i+2]?)⟩

def parseFace (n : ℕ) (s : Array String) (j : ℕ) : Option (Face n) := do
  let i := 3*n+5*j
  let a ← Kasumi.NumericInput.nat? (← s[i]?)
  let b ← Kasumi.NumericInput.nat? (← s[i+1]?)
  if ha : a<n then
    if hb : b<n then
      return ⟨⟨a,ha⟩,⟨b,hb⟩,← asQ (← s[i+2]?),← asQ (← s[i+3]?),← asQ (← s[i+4]?)⟩
    else none
  else none

def showPacket {n : ℕ} (s : Ordering) (x : Packet (Fin n)) : String :=
  let idx := List.finRange n
  String.intercalate " " ([showTag s,showQ x.atParam] ++
    idx.map (fun i => showQ (x.primal i)) ++ idx.map (fun i => showQ (x.dual i)))

def parseVector (n : ℕ) (s : Array String) (offset : ℕ) : Option (QVec (Fin n)) := do
  let u ← (Array.range n).mapM (fun i => do asQ (← s[offset+i]?))
  if h : u.size = n then
    return fun i => u[i.val]'(by rw [h]; exact i.isLt)
  else none

def parsePacket (n : ℕ) (s : Array String) (offset : ℕ) :
    Option (Ordering × Packet (Fin n)) := do
  let label ← s[offset]?
  let tag ← match label with
    | "lt" => some Ordering.lt
    | "eq" => some Ordering.eq
    | "gt" => some Ordering.gt
    | _ => none
  let t ← asQ (← s[offset+1]?)
  let z ← parseVector n s (offset+2)
  let y ← parseVector n s (offset+2+n)
  return (tag,⟨t,z,y⟩)

def processRow {n m : ℕ} (a : Data (Fin n) (Fin m)) (mode : String) (q : ℚ)
    (fields : List String) (s : Array String) (offset : ℕ) : Option String := do
  let c := sparse a
  if mode="--check" then
    let (tag,packet) ← parsePacket n s offset
    return if Kasumi.PressureExact.check c q tag packet then "accepted " ++ showTag tag
           else "rejected"
  else
    let labels := classify a
    if mode="--scheduled" then
      let result := scheduled labels c q
      return showResult q result.report ++ " " ++ toString result.calls
    let report := if mode="--block" then solve c q
                  else if mode="--scheduled-certificate" then (scheduled labels c q).report
                  else runFast labels c q
    if mode="--certificate" || mode="--scheduled-certificate" then
      let packet := makePacket labels c report
      return String.intercalate " " fields ++ " " ++
        showPacket (Kasumi.PressureExact.sign q report) packet
    else return showResult q report

def row (mode : String) (fields : List String) : Option String := do
  let ns::ms::qs::data := fields | none
  let n ← Kasumi.NumericInput.nat? ns
  let m ← Kasumi.NumericInput.nat? ms
  let q ← asQ qs
  let s := data.toArray
  let offset := 3*n+5*m
  let extra := if mode="--check" then 2+2*n else 0
  if s.size ≠ offset+extra then none else
    let vs ← (Array.range n).mapM (parseVertex s)
    let es ← (Array.range m).mapM (parseFace n s)
    if hv : vs.size = n then
      if he : es.size = m then
        let v := fun i : Fin n => vs[i.val]'(by rw [hv]; exact i.isLt)
        let e := fun i : Fin m => es[i.val]'(by rw [he]; exact i.isLt)
        if ok : (∀ j, 0 < (e j).w) ∧ (∀ i, 0 ≤ (v i).s₀) ∧ (∀ i, 0 ≤ (v i).s₁) then
          let a : Data (Fin n) (Fin m) :=
            ⟨fun i => (e i).src,fun i => (e i).dst,fun i => (e i).w,
             fun i => (v i).s₀,fun i => (v i).s₁,fun i => (e i).u,
             fun i => (v i).p,fun i => (e i).f,ok.1,ok.2.1,ok.2.2⟩
          processRow a mode q fields s offset
        else return "domain"
      else none
    else none

def main (args : List String) : IO Unit := do
  let modes := ["--block", "--certificate", "--check", "--scheduled", "--scheduled-certificate"]
  let mut mode := args.head?.getD ""
  let mut first := args.isEmpty
  if args.length > 1 || (mode ≠ "" && !(modes.contains mode)) then
    throw (IO.userError "invalid pressure-correction mode")
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    if line.trim.isEmpty then continue
    let name::fields := ((line.trim.replace "\t" " ").splitOn " ").filter (fun s => !s.isEmpty)
      | continue
    if first && name = "@mode" then
      let [requested] := fields | throw (IO.userError "expected a mode")
      if !(modes.contains requested) then throw (IO.userError "unknown pressure-correction mode")
      mode := requested
      first := false
      continue
    first := false
    output.putStrLn (name ++ " " ++ (row mode fields).getD "malformed")
    output.flush
