import grid_rotation

/-! One coupled solution for all times, fields, eight ledger entries and simultaneous shock, rotation, surface and solid observations. -/
noncomputable section

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Archive
variable (a : Archive m u K) (hc : m.check = true)

/-- One target trajectory for every field, every thermal reading, every
cumulative difference and every simultaneous event. Each joint certificate
supplies the ledger hypothesis of Transfer.continuum. -/
theorem solve (hp : a.check N = true) :
    ∃ X Y, (a.run hc).Certificate (m.dense hc).mesh N X Y ∧
    (∀ n ≤ N, a.Joint hc n X Y (a.frame (a.timeline N) n)) ∧
    ∀ p : Slice, p.Good N → a.Snapshot hc p X
      (a.frame (a.timeline N) p.n) (a.frame (a.timeline N) (p.n+1)) := by
  obtain ⟨X,Y,hz,f⟩ := a.integrated hc hp
  refine ⟨X,Y,hz,f,fun p ht => ?_⟩
  have hu := a.during p hc (a.passed hp) hz ht
  have hv := a.heat_between p hc hz ht (f _ (le_of_lt ht.1)) (f _ ht.1)
  refine ⟨hu,a.rendered p hc hu,p.clock_eq hz.data.time,hv,fun s => ?_⟩
  have start := hz.physical.solution.initial
  have v := s.measured a hc p start hu
  refine ⟨v,fun b h => ?_⟩
  replace h := Bool.and_eq_true_iff.mp h
  exact ⟨s.active a p hc v hv h.1,
    s.matched a b hc start ((@decide_eq_true_iff _ (s.linkDecision a b)).mp h.2)⟩

end Archive

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Archive
variable (a : Archive m u K) (hc : m.check = true) (g : Tank)
open Rotation

/-- The same two paths represent the four-ray input and the chosen rule.
The formal geometry is the Cartesian cell mask including the boundary.
The pressure knots act only through the gas-cell projection. -/
structure System (N : ℕ) (X Y : Path m.Col) : Prop where
  tank : a.Corresponds g N
  ode : (a.run hc).Certificate (m.dense hc).mesh N X Y
  initial : ∀ j : m.Line, j.val < 2*g.d^3 → (m.dense hc).mesh.row (X 0 0).2 j = 0
  start : At g (X 0 0).2 (a.originProbe g)
  weak : ∀ n < N, ∀ t ∈ Set.Icc 0 (a.run hc).step,
    HasDerivWithinAt (fun s => (X n s).1) (X n t).2 (Set.Icc 0 (a.run hc).step) t ∧
    ∀ w, HasDerivWithinAt (fun s => m.momentum hc (X n s).2 w)
      (pairing ((a.run hc).target.run.applied (a.run hc).step n t) w -
        m.internal hc (X n t) w) (Set.Icc 0 (a.run hc).step) t
  outputs : ∀ n ≤ N, a.Joint hc n X Y (a.frame (a.timeline N) n)
  motion : ∀ p : Slice, p.Good N →
    let f := a.frame (a.timeline N) (p.n+1)
    a.Snapshot hc p X (a.frame (a.timeline N) p.n) f ∧
    At g (X p.n (p.localTime (a.run hc).step)).2 (a.timeProbe g p f.limits)

/-- A whole-tank theorem for any mask and positive mass assembly
passing the stated checks. No continuum error or reference solution is
a hypothesis. The transfer rule, if needed, takes (outputs n hn).transfer. -/
theorem coupled (hp : a.check N = true) (ht : a.geometry g N = true) :
    ∃ X Y, a.System hc g N X Y := by
  obtain ⟨X,Y,ode,joint,motion⟩ := a.solve hc hp
  have solved := ode.physical.solution
  have ha := (a.geometry_iff g).mp ht
  obtain ⟨_,hd,_,_,_,_,_,hz⟩ := show a.Corresponds g N from ha
  refine ⟨X,Y,ha,ode,?_,a.vortex_start g hc solved.initial,
    m.equation hc _ _ _ solved.path,joint,?_⟩
  · intro j h
    rw [hd] at h
    exact a.divergence hc hz solved.initial j h
  intro p h
  have v := motion p h
  exact ⟨v,a.vortex g hc v.storage⟩

/-- This optional stronger test asks for genuine local rotation at a
fixed gas vertex, both initially and at the specified arrival. -/
def rotating (p : Slice) (f : Frame) : Bool :=
  test g (base g.d) (a.originProbe g) &&
    test g (base g.d) (a.timeProbe g p f.limits)

structure Coexist (p : Slice) (s : Site m u K) (b : ℤ) (X : Path m.Col) : Prop where
  at_face : s.Active a p hc X
  initial_trace : s.Coupling a b hc X
  gas : immersed g (base g.d)
  initial : Swirling (physical g (base g.d) (X 0 0).2)
  crossing : Swirling (physical g (base g.d) (X p.n (p.localTime (a.run hc).step)).2)

/-- One slice of one solution. The circulatory stencil at the contact
and the three-dimensional test around the vortex centre are distinct. -/
theorem simultaneous {X Y : Path m.Col} (h : a.System hc g N X Y)
    (p : Slice) (hv : p.Good N) (s : Site m u K) (b : ℤ)
    (hs : s.check a p b (s.measure a p (a.frame (a.timeline N) (p.n+1)).limits)
      (a.frame (a.timeline N) p.n).reading = true)
    (hr : a.rotating g p (a.frame (a.timeline N) (p.n+1)) = true) :
    a.Coexist hc g p s b X := by
  obtain ⟨snap,rot⟩ := h.motion p hv
  obtain ⟨active,link⟩ := (snap.local_event s).2 b hs
  obtain ⟨start,stop⟩ := Bool.and_eq_true_iff.mp hr
  obtain ⟨gas,last⟩ := rot.sound stop
  exact ⟨active,link,gas,(h.start.sound start).2,last⟩

/-- The published case additionally binds the mask to its rational sphere,
the entire initial velocity to the discrete curl, and every ray to that
initial field. The check is over values, independent of names or file paths. -/
theorem benchmark (hp : a.check N = true) (ht : Benchmark.check a N = true)
    (p : Slice) (hv : p.Good N) (s : Site m u K) (b : ℤ)
    (hs : s.check a p b (s.measure a p (a.frame (a.timeline N) (p.n+1)).limits)
      (a.frame (a.timeline N) p.n).reading = true)
    (hr : a.rotating Benchmark.grid p (a.frame (a.timeline N) (p.n+1)) = true) :
    Benchmark.Reference a N ∧ ∃ X Y,
      a.System hc Benchmark.grid N X Y ∧ a.Coexist hc Benchmark.grid p s b X := by
  have ref := Benchmark.reference a ht
  obtain ⟨X,Y,H⟩ := a.coupled hc _ hp ((a.geometry_iff _).mpr ref.mesh)
  exact ⟨ref,X,Y,H,a.simultaneous hc _ H p hv s b hs hr⟩

end Archive

end Kasumi.Grid.Integer.Sparse

end

#print axioms Kasumi.Grid.Integer.Sparse.Archive.solve
#print axioms Kasumi.Grid.Integer.Sparse.Archive.coupled
#print axioms Kasumi.Grid.Integer.Sparse.Archive.simultaneous
#print axioms Kasumi.Grid.Integer.Sparse.Archive.benchmark
