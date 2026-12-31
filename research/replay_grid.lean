import grid_solution

/-!
Reconstruct an Archive from the additive integer record saved by KASUMI CAE.
This file is a reader and a producer of candidates. Archive.check and
Archive.geometry, Archive.frame and Site.check are part of Archive.coupled.
The additional Benchmark.check and Archive.rotating predicates in the
standard run are the hypotheses of Archive.benchmark.
No CLI option disables either check.
-/

open Kasumi.Grid Kasumi.Grid.Incident Kasumi.Grid.Integer.Sparse

namespace GridReplay

def integers (f : IO.FS.Handle) : IO (List ℤ) := do
  let line ← f.getLine
  let some ns := (line.trim.splitOn " ").mapM String.toInt?
    | throw (IO.userError "invalid or truncated integer record")
  return ns

def vectorLine (f : IO.FS.Handle) (n : ℕ) : IO (Array ℤ) := do
  let xs := (← integers f).toArray
  unless xs.size = n do throw (IO.userError "incorrect face count")
  return xs

def entries : List ℤ → Option (List (ℕ × ℤ))
  | [] => some []
  | i :: v :: tail => do
    guard (0 ≤ i)
    return (i.toNat,v) :: (← entries tail)
  | [_] => none

def loadMesh (f : IO.FS.Handle) (u : Units) (cols rows : ℕ) : IO Model := do
  let masses ← vectorLine f cols
  let mut acc := #[]
  for _ in [0:rows] do
    let k :: d :: c :: rest ← integers f | throw (IO.userError "bad strain data")
    let some pairs := entries rest | throw (IO.userError "malformed incidence")
    if h : 0 ≤ c ∧ c.toNat < 4 then
      acc := acc.push (⟨pairs,k,d,⟨c.toNat,h.2⟩⟩ : Row)
    else throw (IO.userError "unknown dissipation channel")
  let m : Model := ⟨u.T,16,u.V,u.n^3,masses,acc⟩
  unless m.check do throw (IO.userError "failed mass, incidence or coefficient check")
  return m

def gas (f : IO.FS.Handle) (m : Model) (u : Units) :
    IO (m.Line × (Fin 4 → Column u) × Column u) := do
  let j :: tail ← integers f | throw (IO.userError "missing gas cell")
  let cols := tail.toArray
  unless cols.size = 15 do throw (IO.userError "expected five rays per cell")
  if h : 0 ≤ j ∧ j < 2*u.n^3 ∧ j.toNat < m.rows.size then
    let ray (i : ℕ) : IO (Column u) := do
      let some c := column? u (j%(2*u.n)) (cols.getD (3*i) 0) (cols.getD (3*i+1) 0)
          (cols.getD (3*i+2) 0) | throw (IO.userError "invalid shock parameters")
      return c
    return (⟨j.toNat,h.2.2⟩,![← ray 1,← ray 2,← ray 3,← ray 4],← ray 0)
  else throw (IO.userError "invalid gas cell address")

def advance (m : Model) (v : Motion) : Motion :=
  ⟨Array.ofFn (fun i : m.Col => get v.D i + get v.W i),
   Array.ofFn (fun i : m.Col => 2 * get v.W i - get v.V i),#[]⟩

def base (m : Model) (c : Settings) (x : Motion) : Array ℤ :=
  Array.ofFn fun i : m.Col => 2*c.amp*(get x.W i - get x.V i)

/-- Direct recurrence on the full polynomial, using arbitrary-precision
integers. The CAE evaluates a split form to keep sparse products small. -/
def proposal (m : Model) (c : Settings) (x : Motion)
    (F G : Array ℤ) (d v : Array ℤ) (j : ℕ) : Array ℤ :=
  if c.degree ≤ j+1 then Array.replicate m.m2.size 0
  else if c.degree = 2 then base m c x
  else
    let load := m.applyBT (m.line1 (m.applyB d) (m.applyB v))
    let step := (j:ℤ)+1
    let inertia := m.C*m.T^2*step*(step+1)
    let factor := 2*m.C*m.T*c.amp
    Array.ofFn fun i : m.Col =>
      let den := inertia * get m.m2 i
      let force := if j = 0 then get F i else if j = 1 then get G i - get F i else 0
      let y := get load i - factor * force
      ((den/2-y)/den) * (step+1)

def series (m : Model) (c : Settings) (x : Motion)
    (F G d0 v0 : Array ℤ) : Series := Id.run do
  let mut d := d0
  let mut v := v0
  let mut ds := #[d]
  let mut vs := #[v]
  for j in [0:c.degree] do
    let w := proposal m c x F G d v j
    d := v.map (fun y => y / ((j:ℤ)+1))
    v := w
    ds := ds.push d
    vs := vs.push v
  return ⟨ds,vs,F,G⟩

abbrev Cases (m : Model) (u : Units) :=
  Array (m.Line × (Fin 4 → Column u) × Column u)

def restore (m : Model) {u : Units} {K : ℕ} (c : Settings)
    (b : Beam m.Line (Fin K) u) (N : ℕ) (xs : ℕ → Motion) : Track m u K := Id.run do
  let mut d := amplify c.amp (xs 0).D
  let mut v := amplify c.amp (xs 0).V
  let mut F := m.beamForce b 0
  let mut table := #[]
  for i in [0:N] do
    let G := m.beamForce b (i+1)
    let s := series m c (xs i) F G d v
    d := finish m.m2.size c.degree s.D
    v := finish m.m2.size c.degree s.V
    table := table.push s
    F := G
  let final : Series := ⟨#[d],#[v],#[],#[]⟩
  return ⟨b,fun i => table.getD i final⟩

def assemble (f : IO.FS.Handle) (m : Model) (u : Units) (c : Settings)
    (cells : Cases m u) (N : ℕ) (single : Bool) : IO (Archive m u cells.size) := do
  let v ← vectorLine f m.m2.size
  let mut records := #[]
  let mut x : Motion := ⟨Array.replicate m.m2.size 0,v,#[]⟩
  for _ in [0:N] do
    let y := {x with W := ← vectorLine f m.m2.size}
    records := records.push y
    x := advance m y
  let xs (i : ℕ) := records.getD i x
  let fine : Beam m.Line (Fin cells.size) u := ⟨fun i => cells[i].1,fun i => cells[i].2.1⟩
  let low : Beam m.Line (Fin cells.size) u := ⟨fun i => cells[i].1,fun i _ => cells[i].2.2⟩
  let target := Task.spawn fun _ => restore m c fine N xs
  let chosen := if single then none else some (restore m c low N xs)
  return ⟨c,target.get,chosen,xs⟩

def four (v : Fin 4 → ℚ) : List ℚ := [v 0,v 1,v 2,v 3]

def rational (q : ℚ) : String := s!"{q.num}/{q.den}"

def numbers (r : Readout) (bits : ℕ) : List ℚ :=
  List.ofFn r.values ++ List.ofFn (r.bars bits) ++
    [r.total,r.totalBar bits,r.stopped,r.netError bits,r.cap,r.chosenCost,r.targetCost] ++
    four r.chosenHeat ++ four r.midHeat ++ [r.sampled,r.chosenShock,r.chosenSlack]

def outputs (x : Frame) (bits : ℕ) : List ℚ :=
  let d := x.limits
  numbers x.reading bits ++ [d.velocity,d.displacement,d.correctedV,d.correctedD,
    d.midpointV,d.midpointD,x.energy,x.work]

def signals {m : Model} {u : Units} {K : ℕ} (a : Archive m u K) (s : Site m u K)
    (p : Slice) (r : Encounter) (lo hi : Frame) : List ℚ :=
  let c := s.incident a
  let bands := List.ofFn (heatBands a.settings.bits lo.reading hi.reading)
  [p.clock u,(c.q:ℚ)/u.R,(c.s:ℚ)/u.R,(c.x0:ℚ)/u.R,Site.front c p,
    s.normal a,s.upstream a,r.initialCurl,
    r.displacement.value,r.displacement.radius,r.vertical.value,r.vertical.radius,
    r.strain.value,r.strain.radius,r.curl.value,r.curl.radius,
    r.contact.value,r.contact.radius,r.load,r.power.value,r.power.radius,
    Reading.radiusFor hi.limits.correctedD,Reading.radiusFor hi.limits.correctedV] ++
    bands.flatMap (fun b => [b.left,b.right])

def encounter {m : Model} {u : Units} {K : ℕ} (f : IO.FS.Handle)
    (a : Archive m u K) (t : Timeline) (N : ℕ) (g : Tank) (benchmark : Bool) : IO ℕ := do
  let values ← integers f
  if values == [0] then
    if benchmark then throw (IO.userError "benchmark requires an arrival")
    return 0
  let [1,b,i,num,den,x,y,z,X,Y,Z,spring,beam,ray] := values
    | throw (IO.userError "invalid encounter address")
  unless values.all (0 ≤ ·) && i < N && 0 < den && num ≤ den && spring < m.rows.size do
    throw (IO.userError "encounter outside the archive")
  let p : Slice := ⟨i.toNat,(num:ℚ)/den⟩
  unless p.w.den = den.toNat && p.w.num = num do
    throw (IO.userError "noncanonical time fraction")
  let address : Address := ⟨⟨x.toNat,y.toNat,z.toNat⟩,⟨X.toNat,Y.toNat,Z.toNat⟩,
    spring.toNat,beam.toNat,ray.toNat⟩
  let .isTrue h := address.rangeDecision m u K
    | throw (IO.userError "invalid face or ray index")
  let s : Site m u K := ⟨address,h⟩
  let lo := a.frame t p.n
  let hi := a.frame t (p.n+1)
  let e := s.measure a p hi.limits
  unless s.check a p b e lo.reading do
    throw (IO.userError "unresolved motion, heat, trace or front at the supplied site")
  let first := a.originProbe g
  let last := a.timeProbe g p hi.limits
  let spin := Rotation.test g (Rotation.base g.d) first &&
    Rotation.test g (Rotation.base g.d) last
  if benchmark then
    unless spin && a.rotating Benchmark.grid p hi do
      throw (IO.userError "benchmark requires a resolved three-dimensional rotation")
  IO.eprintln s!"Gas vertex with non-real eigenpair both initially and on arrival: {spin}"
  let obs := signals a s p e lo hi ++ [first.value,last.value,last.radius]
  unless (← f.getLine) == String.intercalate " " (obs.map rational) ++ "\n" do
    throw (IO.userError "contact readings differ")
  unless (← vectorLine f m.m2.size) == a.recordedD p do
    throw (IO.userError "arrival displacement field differs")
  unless (← vectorLine f m.m2.size) == a.recordedV p do
    throw (IO.userError "arrival velocity field differs")
  IO.eprintln s!"Resolved a simultaneous encounter at t={rational (p.clock u)}, {obs.length} rational readings and {2*m.m2.size} face values"
  return obs.length

def replay (benchmark : Bool) (file : String) : IO Unit := do
  let start ← IO.monoMsNow
  let f ← IO.FS.Handle.mk file .read
  unless (← f.getLine).trim == "KASUMI-GRID 4" do throw (IO.userError "bad file header")
  let [n,steps,faces,rows,nGas,order,amp,bits,single] ← integers f
    | throw (IO.userError "expected nine grid settings")
  unless 6 ≤ n ∧ n ≤ 24 ∧ 8 ≤ steps ∧ steps ≤ 512 ∧ n^3*steps ≤ 2600000 ∧
      faces = n^2*(6*n-5) ∧ 0 < rows ∧ rows ≤ 64*n^3 ∧ 0 < nGas ∧ nGas ≤ 2*n^3 ∧
      (single = 0 ∨ single = 1) ∧ 2 ≤ order ∧ order ≤ 18 ∧ bits = 72 ∧ 0 < amp do
    throw (IO.userError "bad grid dimensions or scales")
  let N := steps.toNat
  let some u := units? n (2*steps) 4096 256 (2^36)
    | throw (IO.userError "invalid units")
  let c : Settings := ⟨order.toNat,amp,bits.toNat⟩
  let m ← loadMesh f u faces.toNat rows.toNat
  let mut cells : Cases m u := #[]
  for _ in [0:nGas.toNat] do
    let row ← gas f m u
    unless cells.back?.all (fun r => r.1.val < row.1.val) do
      throw (IO.userError "gas cells must be strictly increasing")
    cells := cells.push row
  IO.eprintln s!"Checked mesh, {m.m2.size} face coordinates, {cells.size} gas cells"
  let a ← assemble f m u c cells N (single == 1)
  let g := Tank.recover m n.toNat N
  unless a.geometry g N do throw (IO.userError "Cartesian operator or gas projection differs")
  IO.eprintln "Rebuilt all Cartesian mass, strain, interface and surface rows"
  if benchmark then
    unless Benchmark.check a N do throw (IO.userError "benchmark initial data differ")
    IO.eprintln "Verified the rational sphere, initial velocity and all incident rays"
  IO.eprintln s!"Reconstructed {N} steps at degree {order} in {(← IO.monoMsNow)-start} ms"
  unless a.check N do throw (IO.userError "Archive.check rejected the trajectory")
  IO.eprintln s!"Archive.check passed after {(← IO.monoMsNow)-start} ms"
  let t := a.timeline N
  let mut matched ← encounter f a t N g benchmark
  let mut startEnergy := 0
  for i in [0:N+1] do
    let x := a.frame t i
    let r := x.reading
    if i = 0 then startEnergy := x.energy
    unless r.check do throw (IO.userError s!"invalid signs at step {i}")
    unless r.stopped == r.sampled + x.work + startEnergy - x.energy do
      throw (IO.userError s!"stopped balance failed at step {i}")
    let q := outputs x c.bits
    let line ← f.getLine
    unless line == String.intercalate " " (q.map rational) ++ "\n" do
      throw (IO.userError s!"computed receipt differs from the saved rational data at step {i}")
    matched := matched + q.length
    if i > 0 && i%16 == 0 then
      IO.eprintln s!"{i}/{N} · {matched} rational values checked"
  unless (← f.getLine).isEmpty do throw (IO.userError "trailing data")
  IO.println s!"Checked {N} steps, {faces} faces, {rows} rows and {matched} rational outputs in {(← IO.monoMsNow)-start} ms"

end GridReplay

def main (args : List String) : IO Unit := do
  let standard := args.head? == some "--benchmark"
  let files := if standard then args.drop 1 else args
  if files.isEmpty then throw (IO.userError "expected a coupled-grid.txt file")
  files.forM (GridReplay.replay standard)
