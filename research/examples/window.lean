import NumericInput
import WindowProbe
import WindowDirect

/- Raw closed pressure windows in arbitrary order, one per tile.
   id solve  n lo hi s t eta m dt... M0...M(n-1) l1 u1 ... ln un [? K...]
   id refine n lo hi s t eta m dt... M0...M(n-1) l1 u1 ... ln un ? K
   id record n lo hi s t eta m dt... M0...M(n-1) l1 u1 ... ln un
   id reduce n lo hi s t eta m dt... M0...M(n-1) l1 u1 ... ln un
   id test   n lo hi s t eta m dt... M0...M(n-1) l1 u1 ... ln un ? C...
   id nested w eta [? K...]
   id design k bits
   id width  w -/
open Kasumi.PressureScan Kasumi.Condition Kasumi.RawRank Kasumi.Window

def nat (s : String) := Kasumi.NumericInput.nat? s
def rat (s : String) := Kasumi.NumericInput.rational s
def fmt (q : ℚ) := toString q.num ++ "/" ++ toString q.den

def flag : Ordering → String
  | .lt => "LT"
  | .gt => "GT"
  | .eq => "EQ"

def pairFields (w : Span) := [fmt w.1,fmt w.2]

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
    !(["solve","refine","record","reduce","test"].contains mode) ||
    ((mode == "record" || mode == "reduce") && !left.isEmpty) ||
    (mode == "test" && left.isEmpty) ||
    (mode == "refine" && left.length != 2)) then none else
    let values ← args.mapM rat
    let grid := values.take M
    let history := ((values.drop M).take N).toArray
    let windows ← pairs (values.drop (M+N))
    let goals ← (left.drop 1).mapM rat
    return ⟨mode,⟨N,← rat a,← rat b,← rat s,← rat t,0,fun i => history[i]?.getD 0⟩,
      grid,← rat e,windows,goals⟩

def price (name method : String) (r : Summary) (flags : List String) : String :=
  let t := r.solution.terms
  let q := [r.products.1,r.products.2,r.shock.1,r.shock.2,r.heatRadius,r.solution.solverRadius,
     r.joint,t.compression,t.shock,t.friction,t.space,t.time,t.iterate]
  String.intercalate " " ([name,method,toString r.count,toString r.solution.order] ++ q.map fmt ++ flags)

/- The reduce mode is the postprocessing corollary in Section 6.
   Its composition is outside the formal claims. The solver and the record
   do not use this mode. In particular touching open gaps must stay separate. -/
def joinOpen (acc : List Span) (p : Span) : List Span :=
  match acc with
  | [] => [p]
  | q::qs => if p.1<q.2 then (q.1,max p.2 q.2)::qs else p::acc

def mergedOpen (gaps : List Span) : List Span :=
  (gaps.mergeSort fun a b => a.1≤b.1).foldl joinOpen []

def minimalRecord (o : Data) (B : List Span) : Option Kasumi.Window.Record :=
  let J := compact o B
  let tagged := (mergedOpen J.2).map fun p => (p,probe o J p.1,probe o J p.2)
  let feasible := tagged.any (fun z => z.2.1 || z.2.2) ||
    anyPoint (matrices (plain o)) (testsFor o B) (limitsQ (plain o))
  if !feasible then none else
    some (tagged.foldl (fun (v : Kasumi.Window.Record) z =>
      match z.2.1,z.2.2 with
      | true,true => (v.1,z.1::v.2)
      | true,false => ((v.1.1,min v.1.2 z.1.1),v.2)
      | false,true => ((max v.1.1 z.1.2,v.1.2),v.2)
      | false,false => v) (J.1,[]))

def showRecord (name mode : String) (J : Kasumi.Window.Record) :=
  String.intercalate " " ([name,mode] ++ pairFields J.1 ++
    [toString J.2.length] ++ J.2.flatMap pairFields)

def reply (name : String) (j : Job) : String :=
  let o := j.o
  let B := j.spans
  let g := j.grid
  let η := j.tolerance
  if !admitted o B g η then name ++ " domain"
  else if j.mode == "record" then showRecord name j.mode (compact o B)
  else if j.mode == "reduce" then
    match minimalRecord o B with
    | none => name ++ " absent"
    | some J => showRecord name j.mode J
  else if j.mode == "test" then
    let J := compact o B
    String.intercalate " " ([name,"test"] ++
      j.targets.map fun q => if probe o J q then "YES" else "NO")
  else
    match hr : broadSolve (plain o) (testsFor o B) g η with
    | none => name ++ " domain"
    | some none => name ++ " absent"
    | some (some r) =>
      if j.mode == "refine" then
        match tightenAny hr (j.targets.headD 0) with
        | none => name ++ " unattainable"
        | some (δ,z) => price name "refine" z [fmt δ]
      else
        price name "solve" r (j.targets.map fun q =>
          flag (askAny hr q).outcome ++ "/" ++ flag (RealCenter.query hr q))

def request (name : String) (fields : List String) : Option String := do
  match fields with
  | "nested"::v::e::suffix =>
    let w ← rat v
    let η ← rat e
    if !suffix.isEmpty && (suffix.head? != some "?" || suffix.length < 2) then none else
      let goals ← (suffix.drop 1).mapM rat
      if w<1 ∨ 2<w ∨ η≤0 then return name ++ " domain"
      return price name "nested" (nestedReport η) (goals.map fun R =>
        flag (comparePrice freePrice R) ++ "/" ++ flag (comparePrice (physicalPrice w) R))
  | ["design",v,bits] =>
    let k ← rat v
    let n ← nat bits
    if k<1 ∨ 2<k then return name ++ " domain"
    let (l,u) := widths k (n+3)
    let exactField := match exactWidth k with | none => "none" | some t => fmt t
    return String.intercalate " " ([name,"design",exactField] ++ [l,u,factor u,factor l].map fmt)
  | ["width",v] =>
    let w ← rat v
    if w<1 ∨ 2<w then return name ++ " domain"
    return String.intercalate " " ([name,"width",fmt (notch w),fmt (factor w)] ++
      (nested w).flatMap pairFields)
  | _ => return reply name (← parseJob fields)

def main : IO Unit := do
  let source ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← source.getLine
    if line.isEmpty then break
    let name::fields := (line.trim.splitOn " ").filter (fun s => !s.isEmpty) | continue
    out.putStrLn ((request name fields).getD (name ++ " malformed"))
    out.flush
