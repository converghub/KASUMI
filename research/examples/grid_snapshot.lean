import grid_contact

/-! Continuous-time motion, dyadic storage and signed observations at the material face. -/
noncomputable section

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

/-- A signed linear observation and an outward absolute error allowance. -/
structure Reading where
  value : ℚ
  radius : ℚ

namespace Reading

def Valid (c : Reading) (x : ℝ) := |(c.value:ℝ)-x| ≤ (c.radius:ℝ)
def gap (c : Reading) := |c.value| - c.radius
def difference (a b : Reading) : Reading := ⟨a.value-b.value,a.radius+b.radius⟩
def weight (q : ℚ) (c : Reading) : Reading := ⟨q*c.value,|q| * c.radius⟩

variable {a b : Reading} {x y : ℝ}

theorem subtract (ha : a.Valid x) (hb : b.Valid y) :
    (a.difference b).Valid (x-y) := by
  unfold Valid difference
  simp only [Rat.cast_sub,Rat.cast_add]
  rw [show (a.value:ℝ) - b.value - (x-y) = (a.value-x)-(b.value-y) by ring]
  exact (abs_sub _ _).trans (add_le_add ha hb)

theorem scaled (ha : a.Valid x) (q : ℚ) :
    (a.weight q).Valid ((q:ℝ)*x) := by
  unfold Valid weight
  simp only [Rat.cast_mul,Rat.cast_abs,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

theorem lower (ha : a.Valid x) :
    (a.gap:ℝ) ≤ |x| := by
  rw [gap,Rat.cast_sub,Rat.cast_abs]
  exact sub_le_comm.mp ((le_abs_self _).trans
    ((abs_abs_sub_abs_le_abs_sub _ _).trans ha))

theorem separated (ha : a.Valid x) (h : 0 < a.gap) : x ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (Rat.cast_pos.mpr h) (lower ha))

theorem positive (ha : a.Valid x) (h : a.radius < a.value) : 0 < x := by
  have hh : (a.radius:ℝ) < a.value := by exact_mod_cast h
  have := (le_abs_self _).trans ha
  linarith

end Reading

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

/-- Applies componentwise to cell-centre averages, vertex interpolation
and to subsequent positive interpolations. Fixed walls supply zero. -/
theorem reconstructed {I : Type} [Fintype I] {v x : I → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hv : ∀ i, |v i - x i| ≤ b)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1) :
    |(∑ i, w i * v i) - ∑ i, w i * x i| ≤ b := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * b := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hv i) (hw i)
    _ ≤ b := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hb hs

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Reading

/-- The local scene stores both face vectors in signed units of 2⁻⁴⁰.
One extra unit covers conversion to the dyadic positions and speeds. -/
def scale : ℤ := 1099511627776
def encode (q : ℚ) : ℤ := ⌊q * (scale:ℚ)⌋
def quantum : ℚ := 1/(scale:ℚ)
def radiusFor (b : ℚ) := quantum+b

theorem roundoff (q : ℚ) :
    |((encode q:ℝ)/scale)-q| ≤ (quantum:ℝ) := by
  have h : (encode q:ℚ) ≤ q*(scale:ℚ) ∧
      q*(scale:ℚ) < (encode q:ℚ)+1 := Int.floor_eq_iff.mp rfl
  have a := (Rat.cast_le (K:=ℝ)).mpr h.1
  have b := (Rat.cast_lt (K:=ℝ)).mpr h.2
  simp only [Rat.cast_mul,Rat.cast_intCast,Rat.cast_add,Rat.cast_one] at a b
  have hs : (0:ℝ) < scale := by norm_num [scale]
  rw [quantum,Rat.cast_div,Rat.cast_one,Rat.cast_intCast,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hs).mpr a)),
    sub_le_iff_le_add,← add_div,le_div_iff₀ hs]
  rw [add_comm]
  exact b.le

theorem stored {q b : ℚ} {x : ℝ} (h : |(q:ℝ)-x| ≤ (b:ℝ)) :
    |(encode q:ℝ)/scale-x| ≤ (radiusFor b:ℝ) := by
  rw [radiusFor,Rat.cast_add]
  exact (abs_sub_le _ (q:ℝ) _).trans (add_le_add (roundoff q) h)

end Reading

namespace Archive
variable (a : Archive m u K) (p : Slice)

def recordedD := Array.ofFn (fun i : m.Col => Reading.encode (a.locationAt p i))
def recordedV := Array.ofFn (fun i : m.Col => Reading.encode (a.velocityAt p i))

variable (hc : m.check = true)

def Rendered (X : Path m.Col) (e : Envelope) : Prop :=
  let t := p.localTime (a.run hc).step
  ∀ i : m.Col,
    |(get (a.recordedD p) i:ℝ)/Reading.scale-(X p.n t).1 i| ≤
      (Reading.radiusFor e.correctedD:ℝ) ∧
    |(get (a.recordedV p) i:ℝ)/Reading.scale-(X p.n t).2 i| ≤
      (Reading.radiusFor e.correctedV:ℝ)

theorem rendered {X : Path m.Col} {e : Envelope} (h : a.During p hc X e) :
    a.Rendered p hc X e := by
  intro i
  rw [recordedD,recordedV,read_ofFn _ i,read_ofFn _ i]
  exact ⟨Reading.stored (h i).2.1,Reading.stored (h i).1⟩

end Archive

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

/-- Measurements in a common z slice. The circulation is the z
component of the staggered curl around four neighbouring gas cells. -/
structure Encounter where
  initialCurl : ℚ
  displacement : Reading
  vertical : Reading
  strain : Reading
  curl : Reading
  contact : Reading
  load : ℚ
  power : Reading

namespace Site
variable (s : Site m u K) (a : Archive m u K)

/-- Sign convention d(v_y)/dx - d(v_x)/dy. -/
def circulation {α : Type} [Sub α] [Mul α] (d : α) (v : m.Col → α) :=
  d*((v (s.face 6)-v (s.face 5)) - (v (s.face 4)-v (s.face 3)))

def measure (p : Slice) (e : Envelope) : Encounter :=
  let d := (u.n:ℚ)
  let x (i : Fin 7) : Reading := ⟨a.locationAt p (s.face i),e.correctedD⟩
  let v (i : Fin 7) : Reading := ⟨a.velocityAt p (s.face i),e.correctedV⟩
  let start (i : m.Col) : ℚ := (get (a.motion 0).V i.val:ℚ) / m.S
  let f := a.appliedAt p (s.face 1)
  ⟨s.circulation d start,x 0,v 0, ((x 1).difference (x 2)).weight d,
    (((v 6).difference (v 5)).difference ((v 4).difference (v 3))).weight d,
    v 1,f,(v 1).weight f⟩

variable (hc : m.check = true)

/-- Every signal concerns the target path and the prescribed pressure
force. Power is the contribution at one face to external work rate. -/
structure Valid (p : Slice) (X : Path m.Col) (r : Encounter) : Prop where
  initial : (r.initialCurl:ℝ) = s.circulation (u.n:ℝ) (X 0 0).2
  height : r.displacement.Valid ((X p.n (p.localTime (a.run hc).step)).1 (s.face 0))
  vertical : r.vertical.Valid ((X p.n (p.localTime (a.run hc).step)).2 (s.face 0))
  strain : r.strain.Valid ((u.n:ℝ) * ((X p.n (p.localTime (a.run hc).step)).1 (s.face 1) - (X p.n (p.localTime (a.run hc).step)).1 (s.face 2)))
  curl : r.curl.Valid (s.circulation (u.n:ℝ) (X p.n (p.localTime (a.run hc).step)).2)
  contact : r.contact.Valid ((X p.n (p.localTime (a.run hc).step)).2 (s.face 1))
  force : (r.load:ℝ) = (a.run hc).target.run.applied (a.run hc).step p.n (p.localTime (a.run hc).step) (s.face 1)
  power : r.power.Valid ((a.run hc).target.run.applied (a.run hc).step p.n (p.localTime (a.run hc).step) (s.face 1) *
    (X p.n (p.localTime (a.run hc).step)).2 (s.face 1))

theorem measured (p : Slice) {X : Path m.Col} {e : Envelope}
    (h₀ : X 0 0 = (a.run hc).states 0) (hx : a.During p hc X e) :
    s.Valid a hc p X (s.measure a p e) := by
  have dx (i : Fin 7) :
      (Reading.mk (a.locationAt p (s.face i)) e.correctedD).Valid ((X p.n (p.localTime (a.run hc).step)).1 (s.face i)) :=
    (hx _).2.1
  have dv (i : Fin 7) :
      (Reading.mk (a.velocityAt p (s.face i)) e.correctedV).Valid ((X p.n (p.localTime (a.run hc).step)).2 (s.face i)) :=
    (hx _).1
  have hf := (hx (s.face 1)).2.2
  refine ⟨?_,dx 0,dv 0,?_,?_,dv 1,hf,?_⟩
  · rw [h₀]
    simp only [measure,circulation,Rat.cast_mul,Rat.cast_intCast,Rat.cast_sub,Rat.cast_div]
    rfl
  · have h := Reading.scaled (Reading.subtract (dx 1) (dx 2)) u.n
    rw [Rat.cast_intCast] at h
    exact h
  · have h := Reading.scaled (Reading.subtract (Reading.subtract (dv 6) (dv 5))
      (Reading.subtract (dv 4) (dv 3))) u.n
    rw [Rat.cast_intCast] at h
    exact h
  rw [← hf]
  exact Reading.scaled (dv 1) _

end Site

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Site
variable (s : Site m u K) (a : Archive m u K) (p : Slice)

/-- Check a simultaneous event at a rational time, using the last
completed cumulative ledger as a lower bound for heat. -/
def Resolved (r : Encounter) (l : Readout) : Prop :=
  s.OnMesh a ∧ s.arrives a p ∧ (s.incident a).q ≠ (s.incident a).s ∧
  r.initialCurl ≠ 0 ∧ 0 < r.displacement.gap ∧ 0 < r.vertical.gap ∧
  0 < r.strain.gap ∧ 0 < r.curl.gap ∧
  0 < r.contact.gap ∧ r.power.radius < r.power.value ∧
  ∀ i : Fin 5, l.bars a.settings.bits (i.castLE (by decide)) < l.values (i.castLE (by decide))

def resolvedDecision (r : Encounter) (l : Readout) : Decidable (s.Resolved a p r l) := by
  unfold Resolved arrives
  letI := s.onMeshDecision a
  infer_instance

def accepts (r : Encounter) (l : Readout) : Bool :=
  @decide _ (s.resolvedDecision a p r l)

theorem accepts_iff (r : Encounter) (l : Readout) :
    s.accepts a p r l = true ↔ s.Resolved a p r l :=
  @decide_eq_true_iff _ (s.resolvedDecision a p r l)

variable (hc : m.check = true)

/-- At the time that the prescribed ray reaches the gas/solid face
in material coordinates. The work rate is a single contribution to
external power. Loading uses the interpolated four-ray cell pressure. -/
structure Active (X : Path m.Col) : Prop where
  geometry : s.OnMesh a
  source : ∀ j, s.receives a j = if j = s.axis then -1 else 0
  specific : a.appliedAt p (s.face 1) = s.cellForce a p.n +
    p.w * (s.cellForce a (p.n+1) - s.cellForce a p.n)
  crossing : let r := (s.incident a).ray
    1 < r.q ∧ r.normal ≠ 0 ∧ 0 < r.jump ∧ 0 < Drive.heat r.q ∧
    r.front (p.clock u) = r.a ∧ r.a = (s.atCell.gas.x:ℝ) / u.n
  start : s.circulation (u.n:ℝ) (X 0 0).2 ≠ 0
  height : (X p.n (p.localTime (a.run hc).step)).1 (s.face 0) ≠ 0
  water : (X p.n (p.localTime (a.run hc).step)).2 (s.face 0) ≠ 0
  solid : let x := X p.n (p.localTime (a.run hc).step)
    (u.n:ℝ) * (x.1 (s.face 1) - x.1 (s.face 2)) ≠ 0
  gas : s.circulation (u.n:ℝ) (X p.n (p.localTime (a.run hc).step)).2 ≠ 0
  moving : (X p.n (p.localTime (a.run hc).step)).2 (s.face 1) ≠ 0
  supply : let h := (a.run hc).step
    let t := p.localTime h
    0 < (a.run hc).target.run.applied h p.n t (s.face 1) * (X p.n t).2 (s.face 1)
  heating : ∀ i : Fin 5, 0 < (a.between p hc X).six (i.castLE (by decide))

theorem active {X : Path m.Col} {lo hi : Readout} {r : Encounter}
    (v : s.Valid a hc p X r)
    (b : ∀ i : Fin 5, (heatBands a.settings.bits lo hi i).Valid
      ((a.between p hc X).six (i.castLE (by decide))))
    (h : s.accepts a p r lo = true) : s.Active a p hc X := by
  obtain ⟨mesh,hit,flow,init,hh,hy,hd,hw,hv,hp,hq⟩ := (s.accepts_iff a p _ _).mp h
  refine ⟨mesh,s.alone a mesh,s.applied_cell a p mesh,
    ⟨(s.incident a).ray.incoming,?_,(s.incident a).ray.jump_pos,
      Drive.heat_pos (s.incident a).ray.incoming,s.at_face a p mesh hit⟩,?_,
    Reading.separated v.height hh,Reading.separated v.vertical hy,
    Reading.separated v.strain hd,Reading.separated v.curl hw,
    Reading.separated v.contact hv,Reading.positive v.power hp,?_⟩
  · unfold Ray.normal
    apply sub_ne_zero.mpr
    change ((s.incident a).q:ℝ) / u.R ≠ ((s.incident a).s:ℝ) / u.R
    exact fun eq => flow (Int.cast_injective ((div_left_inj' u.rpos.ne').mp eq))
  · rw [← v.initial]
    exact Rat.cast_ne_zero.mpr init
  exact fun i => lt_of_lt_of_le (Rat.cast_pos.mpr (sub_pos.mpr (hq i))) (b i).1

end Site

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Site
variable (s : Site m u K) (a : Archive m u K) (p : Slice)

def check (b : ℤ) (r : Encounter) (l : Readout) : Bool :=
  s.accepts a p r l && @decide _ (s.linkDecision a b)

end Site

namespace Archive
variable (a : Archive m u K) (hc : m.check = true)

/-- Interpolation at any rational fraction of a step. An optional arrival
record must additionally satisfy the local incidence, pressure projection,
initial trace, shock position, motion, power and heat checks. -/
structure Snapshot (p : Slice) (X : Path m.Col) (lo hi : Frame) : Prop where
  fields : a.During p hc X hi.limits
  storage : a.Rendered p hc X hi.limits
  time : (p.clock u:ℝ) = u.time p.n + p.localTime (a.run hc).step
  heat : ∀ i : Fin 5, (heatBands a.settings.bits lo.reading hi.reading i).Valid
    ((a.between p hc X).six (i.castLE (by decide)))
  local_event : ∀ s : Site m u K, let r := s.measure a p hi.limits
    s.Valid a hc p X r ∧ ∀ b, s.check a p b r lo.reading = true →
      s.Active a p hc X ∧ s.Coupling a b hc X

namespace Snapshot

/-- For any nonempty grid this also encloses convex reconstructions
of the archived face components, with optional zero boundary weight. -/
theorem interpolated {p : Slice} {X : Path m.Col} {lo hi : Frame}
    (h : a.Snapshot hc p X lo hi) (i : m.Col) (w : m.Col → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j ≤ 1) :
    let x := X p.n (p.localTime (a.run hc).step)
    |(∑ j, w j * ((get (a.recordedD p) j:ℝ)/Reading.scale)) - ∑ j, w j * x.1 j| ≤
      (Reading.radiusFor hi.limits.correctedD:ℝ) ∧
    |(∑ j, w j * ((get (a.recordedV p) j:ℝ)/Reading.scale)) - ∑ j, w j * x.2 j| ≤
      (Reading.radiusFor hi.limits.correctedV:ℝ) := by
  have v := h.storage
  exact ⟨reconstructed ((abs_nonneg _).trans (v i).1) (fun j => (v j).1) w hw hs,
    reconstructed ((abs_nonneg _).trans (v i).2) (fun j => (v j).2) w hw hs⟩

end Snapshot

end Archive

end Kasumi.Grid.Integer.Sparse

end

#print axioms Kasumi.Grid.Integer.Sparse.Reading.subtract
#print axioms Kasumi.Grid.Integer.Sparse.Reading.scaled
#print axioms Kasumi.Grid.Integer.Sparse.Reading.lower
#print axioms Kasumi.Grid.Integer.Sparse.Reading.separated
#print axioms Kasumi.Grid.Integer.Sparse.Reading.positive
#print axioms Kasumi.Grid.Integer.Sparse.reconstructed
#print axioms Kasumi.Grid.Integer.Sparse.Reading.roundoff
#print axioms Kasumi.Grid.Integer.Sparse.Reading.stored
#print axioms Kasumi.Grid.Integer.Sparse.Archive.rendered
#print axioms Kasumi.Grid.Integer.Sparse.Site.measured
#print axioms Kasumi.Grid.Integer.Sparse.Site.accepts_iff
#print axioms Kasumi.Grid.Integer.Sparse.Site.active
#print axioms Kasumi.Grid.Integer.Sparse.Archive.Snapshot.interpolated
