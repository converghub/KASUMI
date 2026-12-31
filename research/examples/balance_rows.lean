import GeneralConservative

/-!
Real residuals for the full piecewise-regular balance system. Each site
retains a row per scalar equality and a signed violation per weak inequality.
Strict positivity, regularity, and the geometric hypotheses are kept separate.
The masks, which may depend on the state, must cover each cell and the sheets
up to null sets for that state's measures.
-/
noncomputable section
namespace Kasumi.Validation
open General Coupled MeasureTheory

variable {C E I : Type*} [MeasurableSpace E] [Fintype I]

/-- The first five constructors give 1 + 3 + 1 + 3 + 9 rows per constituent. -/
inductive BulkRow (I : Type*)
  | mass (i : I)
  | momentum (i : I) (j : Axis)
  | energy (i : I)
  | piola (i : I) (a : Axis)
  | evolution (i : I) (j a : Axis)
  | viscosity (i : I)
  | reaction (i l : I) (j : Axis)
  | dissipate (i l : I)
  | exchange

def bulkValue (p : Flow C E I) (c : C) (x : X) : BulkRow I → ℝ
  | .mass i => divergence (p.field c i).mass x
  | .momentum i j => divergence ((p.field c i).momentum j) x - actionAt (p.transfer c x) i j
  | .energy i => divergence (p.field c i).total x - p.input c x i
  | .piola i a => divergence ((p.field c i).column a) x
  | .evolution i j a => divergence ((p.field c i).evolution j a) x
  | .viscosity i => min (p.atPoint c x i).viscous 0
  | .reaction i l j => p.transfer c x i l j - (-p.transfer c x l i j)
  | .dissipate i l =>
      min (workAt (p.transfer c x) (fun j => (p.atPoint c x j).velocity) i l) 0
  | .exchange => ∑ i, p.input c x i

def BulkDomain (p : Flow C E I) (c : C) (x : X) : Prop :=
  ∀ i, (p.atPoint c x i).Regular ∧ 0 < (p.field c i).ρ x

theorem bulk_iff (p : Flow C E I) (c : C) (x : X) :
    Interior p c x ↔ BulkDomain p c x ∧ ∀ r, bulkValue p c x r = 0 := by
  constructor
  · intro h
    refine ⟨fun i => ⟨(h.laws i).regular, (h.laws i).density⟩, ?_⟩
    intro r
    cases r with
    | mass i => exact (h.laws i).mass
    | momentum i j => exact sub_eq_zero.mpr ((h.laws i).momentum j)
    | energy i => exact sub_eq_zero.mpr (h.laws i).energy
    | piola i a => exact (h.laws i).piola a
    | evolution i j a => exact (h.laws i).evolution j a
    | viscosity i => exact min_eq_right (h.viscosity i)
    | reaction i l j => exact sub_eq_zero.mpr (h.reaction i l j)
    | dissipate i l => exact min_eq_right (h.dissipate i l)
    | exchange => exact h.energy
  · rintro ⟨d,h⟩
    exact ⟨fun i => ⟨(d i).1, (d i).2, h (.mass i),
      fun j => sub_eq_zero.mp (h (.momentum i j)), sub_eq_zero.mp (h (.energy i)),
      fun a => h (.piola i a), fun j a => h (.evolution i j a)⟩,
      fun i => min_eq_right_iff.mp (h (.viscosity i)),
      fun i l j => sub_eq_zero.mp (h (.reaction i l j)),
      fun i l => min_eq_right_iff.mp (h (.dissipate i l)), h .exchange⟩

/-- Through mode compares every field of the two traces. -/
inductive TraceRow
  | density
  | velocity (j : Axis)
  | thermal
  | stored
  | entropy
  | stress (j k : Axis)
  | conduction (j : Axis)

def traceValue (a : Face.Trace) : TraceRow → ℝ
  | .density => a.density
  | .velocity j => a.velocity j
  | .thermal => a.thermal
  | .stored => a.stored
  | .entropy => a.entropy
  | .stress j k => a.stress j k
  | .conduction j => a.conduction j

theorem trace_iff (a b : Face.Trace) :
    a = b ↔ ∀ r, traceValue a r - traceValue b r = 0 := by
  constructor
  · rintro rfl r
    exact sub_self _
  · intro h
    have e (r : TraceRow) := sub_eq_zero.mp (h r)
    cases a
    cases b
    rw [Face.Trace.mk.injEq]
    exact ⟨e .density, funext fun j => e (.velocity j), e .thermal, e .stored, e .entropy,
      funext fun j => funext fun k => e (.stress j k), funext fun j => e (.conduction j)⟩

/-- The last row ranges over all pairs of real entropies. This tests the
whole downstream caloric function, not just the two observed values. -/
inductive WaveRow
  | transport
  | forward
  | momentum (j : Axis)
  | total
  | conduction
  | upstream
  | downstream
  | entropy
  | caloric (a b : ℝ)

def waveValue (p : Face.Pair) (f : ℝ → ℝ → ℝ) : WaveRow → ℝ
  | .transport => p.massJump
  | .forward => min (p.minus.massFlux p.normal p.speed) 0
  | .momentum j => p.momentumJump j
  | .total => p.energyJump
  | .conduction => Face.dot p.plus.conduction p.normal - Face.dot p.minus.conduction p.normal
  | .upstream => p.minus.thermal - f p.minus.density p.minus.entropy
  | .downstream => p.plus.thermal - f p.plus.density p.plus.entropy
  | .entropy => min (p.plus.entropy - p.minus.entropy) 0
  | .caloric a b => min (f p.plus.density b - f p.plus.density (min a b)) 0

theorem wave_iff (p : Face.Pair) (f : ℝ → ℝ → ℝ) :
    p.WaveLaw f ↔ ∀ r, waveValue p f r = 0 := by
  constructor
  · intro h r
    cases r with
    | transport => exact sub_eq_zero.mpr h.transport
    | forward => exact min_eq_right h.forward
    | momentum j => exact sub_eq_zero.mpr (h.momentum j)
    | total => exact sub_eq_zero.mpr h.total
    | conduction => exact sub_eq_zero.mpr h.conduction
    | upstream => exact sub_eq_zero.mpr h.upstream
    | downstream => exact sub_eq_zero.mpr h.downstream
    | entropy => exact min_eq_right (sub_nonneg.mpr h.entropy)
    | caloric a b => exact min_eq_right (sub_nonneg.mpr (h.caloric (min_le_right a b)))
  · intro h
    refine ⟨sub_eq_zero.mp (h .transport), min_eq_right_iff.mp (h .forward),
      fun j => sub_eq_zero.mp (h (.momentum j)), sub_eq_zero.mp (h .total),
      sub_eq_zero.mp (h .conduction), sub_eq_zero.mp (h .upstream),
      sub_eq_zero.mp (h .downstream), sub_nonneg.mp (min_eq_right_iff.mp (h .entropy)), ?_⟩
    intro a b hab
    have e : f p.plus.density (min a b) ≤ f p.plus.density b :=
      sub_nonneg.mp (min_eq_right_iff.mp (h (.caloric a b)))
    rwa [min_eq_left hab] at e

inductive MaterialRow
  | friction
  | left
  | right
  | motion
  | traction (j : Axis)
  | balance (j : Axis)
  | total

def materialValue (p : Face.Pair) (k c f : ℝ) (w : Vec) : MaterialRow → ℝ
  | .friction => min k 0
  | .left => Face.dot p.minus.velocity p.normal - p.speed
  | .right => Face.dot p.plus.velocity p.normal - p.speed
  | .motion => Face.dot w p.normal - p.speed
  | .traction j => p.minus.traction p.normal j -
      (k * (p.plus.velocity j - p.minus.velocity j) + c * p.normal j)
  | .balance j => (p.plus.traction p.normal j - p.minus.traction p.normal j) - f * p.normal j
  | .total => p.energyJump - (-Face.dot (fun j => f * p.normal j) w)

theorem material_iff (p : Face.Pair) (k c f : ℝ) (w : Vec) :
    p.MaterialLaw k c f w ↔ ∀ r, materialValue p k c f w r = 0 := by
  constructor
  · intro h r
    cases r with
    | friction => exact min_eq_right h.friction
    | left => exact sub_eq_zero.mpr h.left
    | right => exact sub_eq_zero.mpr h.right
    | motion => exact sub_eq_zero.mpr h.motion
    | traction j => exact sub_eq_zero.mpr (h.traction j)
    | balance j => exact sub_eq_zero.mpr (h.balance j)
    | total => exact sub_eq_zero.mpr h.total
  · intro h
    exact ⟨min_eq_right_iff.mp (h .friction), sub_eq_zero.mp (h .left),
      sub_eq_zero.mp (h .right), sub_eq_zero.mp (h .motion),
      fun j => sub_eq_zero.mp (h (.traction j)), fun j => sub_eq_zero.mp (h (.balance j)),
      sub_eq_zero.mp (h .total)⟩

inductive FaceRow
  | unit
  | through (r : TraceRow)
  | wave (r : WaveRow)
  | material (r : MaterialRow)

/-- Inactive interface modes are padded by zero. -/
def faceValue (p : Face.Pair) : FaceRow → ℝ
  | .unit => Face.dot p.normal p.normal - 1
  | .through r => match p.mode with
    | .through => traceValue p.plus r - traceValue p.minus r
    | _ => 0
  | .wave r => match p.mode with
    | .wave f => waveValue p f r
    | _ => 0
  | .material r => match p.mode with
    | .material k c f w => materialValue p k c f w r
    | _ => 0

def FaceDomain (p : Face.Pair) : Prop :=
  0 < p.minus.density ∧ 0 < p.plus.density

theorem face_iff (p : Face.Pair) :
    p.Laws ↔ FaceDomain p ∧ ∀ r, faceValue p r = 0 := by
  constructor
  · intro h
    refine ⟨⟨h.positive_minus, h.positive_plus⟩, ?_⟩
    have t := h.transmission
    intro r
    cases r with
    | unit => exact sub_eq_zero.mpr h.unit
    | through r =>
      cases hm : p.mode <;> rw [hm] at t <;> simp only [faceValue, hm]
      exact (trace_iff _ _).mp t r
    | wave r =>
      cases hm : p.mode <;> rw [hm] at t <;> simp only [faceValue, hm]
      exact (wave_iff _ _).mp t r
    | material r =>
      cases hm : p.mode <;> rw [hm] at t <;> simp only [faceValue, hm]
      exact (material_iff _ _ _ _ _).mp t r
  · rintro ⟨d,h⟩
    refine ⟨d.1, d.2, sub_eq_zero.mp (h .unit), ?_⟩
    cases hm : p.mode with
    | through =>
      apply (trace_iff _ _).mpr
      intro r
      simpa only [faceValue, hm] using h (.through r)
    | wave f =>
      apply (wave_iff _ _).mpr
      intro r
      simpa only [faceValue, hm] using h (.wave r)
    | material k c f w =>
      apply (material_iff _ _ _ _ _).mpr
      intro r
      simpa only [faceValue, hm] using h (.material r)

/-- The two masks need not have any regularity. Membership is used
pointwise. Full measure is required in 'Domain' for the actual geometry. -/
structure Sites (C E : Type*) where
  bulk : C → Set X
  sheet : Set E

inductive Row (C E I : Type*)
  | body (c : C) (x : X) (r : BulkRow I)
  | face (s : E) (i : I) (r : FaceRow)

def rows (p : Flow C E I) (s : Sites C E) : Row C E I → ℝ
  | .body c x r => (s.bulk c).indicator (fun y => bulkValue p c y r) x
  | .face z i r => s.sheet.indicator (fun y => faceValue (p.face y i) r) z

variable {p : Flow C E I} {s : Sites C E} {c : C} {x : X} {z : E}

theorem rows_body (p : Flow C E I) (hx : x ∈ s.bulk c) (r : BulkRow I) :
    rows p s (.body c x r) = bulkValue p c x r :=
  by rw [rows, Set.indicator_of_mem hx]

theorem rows_body_off (p : Flow C E I) (hx : x ∉ s.bulk c) (r : BulkRow I) :
    rows p s (.body c x r) = 0 :=
  by rw [rows, Set.indicator_of_not_mem hx]

theorem rows_face (p : Flow C E I) (hz : z ∈ s.sheet) (i : I) (r : FaceRow) :
    rows p s (.face z i r) = faceValue (p.face z i) r :=
  by rw [rows, Set.indicator_of_mem hz]

theorem rows_face_off (p : Flow C E I) (hz : z ∉ s.sheet) (i : I) (r : FaceRow) :
    rows p s (.face z i r) = 0 :=
  by rw [rows, Set.indicator_of_not_mem hz]

/-- Row-dependent error budgets are allowed. Inactive sites cost zero. -/
theorem rows_bound_iff (p : Flow C E I) (s : Sites C E)
    {B : Row C E I → ℝ} (hB : ∀ j, 0 ≤ B j) :
    (∀ j, |rows p s j| ≤ B j) ↔
      (∀ c, ∀ x ∈ s.bulk c, ∀ r, |bulkValue p c x r| ≤ B (.body c x r)) ∧
      (∀ z ∈ s.sheet, ∀ i r, |faceValue (p.face z i) r| ≤ B (.face z i r)) := by
  constructor
  · intro h
    constructor
    · intro c x hx r
      rw [← rows_body p hx r]
      exact h _
    · intro z hz i r
      rw [← rows_face p hz i r]
      exact h _
  · rintro ⟨b,a⟩ j
    cases j with
    | body c x r =>
      by_cases hx : x ∈ s.bulk c
      · rw [rows_body p hx]
        exact b c x hx r
      · rw [rows_body_off p hx, abs_zero]
        exact hB _
    | face z i r =>
      by_cases hz : z ∈ s.sheet
      · rw [rows_face p hz]
        exact a z hz i r
      · rw [rows_face_off p hz, abs_zero]
        exact hB _

theorem rows_iff (p : Flow C E I) (s : Sites C E) :
    rows p s = 0 ↔
      (∀ c, ∀ x ∈ s.bulk c, ∀ r, bulkValue p c x r = 0) ∧
      (∀ z ∈ s.sheet, ∀ i r, faceValue (p.face z i) r = 0) := by
  simpa [funext_iff] using rows_bound_iff p s (B := fun _ => 0) (fun _ => le_rfl)

variable [Fintype C]

structure Domain (p : Flow C E I) (s : Sites C E) : Prop where
  geometry : Variation p.geo
  cover : ∀ᵐ x ∂volume.restrict p.geo.zone, ∃! c, x ∈ p.geo.cell c
  regular : RegularCurrents p
  bulk_full : ∀ c, ∀ᵐ x ∂volume.restrict (p.geo.cell c), x ∈ s.bulk c
  sheet_full : ∀ᵐ z ∂p.geo.surface, z ∈ s.sheet
  bulk : ∀ c, ∀ x ∈ s.bulk c, BulkDomain p c x
  face : ∀ z ∈ s.sheet, ∀ i, FaceDomain (p.face z i)

theorem site_iff (h : Domain p s) :
    rows p s = 0 ↔
      (∀ c, ∀ x ∈ s.bulk c, Interior p c x) ∧
      (∀ z ∈ s.sheet, ∀ i, (p.face z i).Laws) := by
  rw [rows_iff]
  exact ⟨fun ⟨b,a⟩ =>
    ⟨fun c x hx => (bulk_iff _ _ _).mpr ⟨h.bulk c x hx, b c x hx⟩,
      fun z hz i => (face_iff _).mpr ⟨h.face z hz i, a z hz i⟩⟩,
    fun ⟨b,a⟩ => ⟨fun c x hx => ((bulk_iff _ _ _).mp (b c x hx)).2,
      fun z hz i => ((face_iff _).mp (a z hz i)).2⟩⟩

theorem solve (h : Domain p s) (r : rows p s = 0) : Solution p := by
  obtain ⟨b,a⟩ := (site_iff h).mp r
  refine ⟨h.geometry, h.cover, h.regular, ?_, ?_⟩
  · intro c
    filter_upwards [h.bulk_full c] with x hx
    exact b c x hx
  · filter_upwards [h.sheet_full] with z hz
    exact a z hz

/-- The quantifier on rows is inside the almost-everywhere statement.
This order matters for the uncountable family of caloric tests. -/
theorem body_ae (h : Solution p) (c : C) :
    ∀ᵐ x ∂volume.restrict (p.geo.cell c), ∀ r, bulkValue p c x r = 0 := by
  filter_upwards [h.interior c] with x hx
  exact ((bulk_iff p c x).mp hx).2

theorem face_ae (h : Solution p) :
    ∀ᵐ z ∂p.geo.surface, ∀ i r, faceValue (p.face z i) r = 0 := by
  filter_upwards [h.transmission] with z hz
  exact fun i => ((face_iff _).mp (hz i)).2

/-- Starting from a solution, take full-measure masks where all the laws
hold jointly. This direction does not assert zero rows on a preset mask. -/
theorem encode (h : Solution p) : ∃ s, Domain p s ∧ rows p s = 0 := by
  let good : Sites C E :=
    ⟨fun c => {x | Interior p c x}, {z | ∀ i, (p.face z i).Laws}⟩
  have d : Domain p good :=
    ⟨h.geometry, h.cover, h.regular, h.interior, h.transmission,
      fun _ _ hx => ((bulk_iff _ _ _).mp hx).1,
      fun _ hz i => ((face_iff _).mp (hz i)).1⟩
  exact ⟨good, d, (site_iff d).mpr ⟨fun _ _ hx => hx, fun _ hz => hz⟩⟩

theorem solution_iff (p : Flow C E I) :
    Solution p ↔ ∃ s, Domain p s ∧ rows p s = 0 :=
  ⟨encode, fun ⟨_,d,r⟩ => solve d r⟩

end Kasumi.Validation
#print axioms Kasumi.Validation.bulk_iff
#print axioms Kasumi.Validation.trace_iff
#print axioms Kasumi.Validation.wave_iff
#print axioms Kasumi.Validation.material_iff
#print axioms Kasumi.Validation.face_iff
#print axioms Kasumi.Validation.rows_body
#print axioms Kasumi.Validation.rows_body_off
#print axioms Kasumi.Validation.rows_face
#print axioms Kasumi.Validation.rows_face_off
#print axioms Kasumi.Validation.rows_bound_iff
#print axioms Kasumi.Validation.rows_iff
#print axioms Kasumi.Validation.site_iff
#print axioms Kasumi.Validation.solve
#print axioms Kasumi.Validation.body_ae
#print axioms Kasumi.Validation.face_ae
#print axioms Kasumi.Validation.encode
#print axioms Kasumi.Validation.solution_iff
