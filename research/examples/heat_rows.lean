import balance_rows
import GeneralAllowance

/-!
Linear heat defects at a fixed reconstructed state, including violations
of action-reaction and energy exchange. No surface heat mismatch estimate is
taken as input. The independent-row bounds need not be attained by fields.
-/
noncomputable section
namespace Kasumi.Validation
open General Coupled MeasureTheory Finset

section Bounds

variable {A : Type*}

/-- Each thermal defect uses finitely many rows even if A is infinite. -/
def projection (w : A →₀ ℝ) (r : A → ℝ) :=
  Finsupp.linearCombination ℝ r w

def width (w : A →₀ ℝ) (ε : A → ℝ) :=
  ∑ a ∈ w.support, |w a| * ε a

def Encloses (r c ε : A → ℝ) : Prop := ∀ a, |r a - c a| ≤ ε a

theorem projection_sub (w : A →₀ ℝ) (r c : A → ℝ) :
    projection w r - projection w c = ∑ a ∈ w.support, w a * (r a - c a) := by
  simp only [projection, Finsupp.linearCombination_apply, Finsupp.sum,
    smul_eq_mul, mul_sub, sum_sub_distrib]

theorem projection_bound (w : A →₀ ℝ) {r c ε : A → ℝ} (h : Encloses r c ε) :
    |projection w r - projection w c| ≤ width w ε := by
  rw [projection_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun a _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h a) (abs_nonneg _)

/-- Choose both ends of the tested range, and interpolate with |σ| ≤ 1.
The test value t may have either sign or be zero. -/
def corner (w : A →₀ ℝ) (c ε : A → ℝ) (t σ : ℝ) (a : A) :=
  c a + σ * (if 0 ≤ w a * t then ε a else -ε a)

theorem corner_inside (w : A →₀ ℝ) (c : A → ℝ) {ε : A → ℝ}
    (hε : ∀ a, 0 ≤ ε a) (t : ℝ) {σ : ℝ} (hs : |σ| ≤ 1) :
    Encloses (corner w c ε t σ) c ε := by
  intro a
  rw [corner, add_sub_cancel_left, abs_mul]
  have k : |if 0 ≤ w a * t then ε a else -ε a| = ε a := by
    split <;> simp [abs_of_nonneg (hε a)]
  rw [k]
  exact mul_le_of_le_one_left (hε a) hs

theorem corner_value (w : A →₀ ℝ) (c ε : A → ℝ) (t σ : ℝ) :
    projection w (corner w c ε t σ) * t =
      projection w c * t + σ * (width w ε * |t|) := by
  rw [← sub_eq_iff_eq_add', ← sub_mul, projection_sub, width, sum_mul, sum_mul, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hit :
      (w a * t) * (if 0 ≤ w a * t then ε a else -ε a) = |w a * t| * ε a := by
    split
    · next ha => rw [abs_of_nonneg ha]
    · next ha => rw [abs_of_neg (lt_of_not_ge ha)]; ring
  rw [corner, add_sub_cancel_left]
  calc
    _ = σ * ((w a * t) * (if 0 ≤ w a * t then ε a else -ε a)) := by ring
    _ = _ := by rw [hit, abs_mul]; ring

theorem projection_corners (w : A →₀ ℝ) (c : A → ℝ) {ε : A → ℝ} (hε : ∀ a, 0 ≤ ε a) :
    ∃ l u, Encloses l c ε ∧ Encloses u c ε ∧
      projection w l = projection w c - width w ε ∧
      projection w u = projection w c + width w ε := by
  refine ⟨corner w c ε 1 (-1), corner w c ε 1 1, corner_inside _ _ hε _ (by simp),
    corner_inside _ _ hε _ (by simp), ?_, ?_⟩
  · simpa [sub_eq_add_neg] using corner_value w c ε 1 (-1)
  · simpa using corner_value w c ε 1 1

/-- Sharp for independent row intervals with the state coefficients held
fixed. Coupled field constraints can exclude the extremal corners. -/
theorem projection_iff (w : A →₀ ℝ) (c : A → ℝ) {ε : A → ℝ} (hε : ∀ a, 0 ≤ ε a)
    (z B : ℝ) :
    (∀ r, Encloses r c ε → |projection w r - z| ≤ B) ↔
      |projection w c - z| + width w ε ≤ B := by
  constructor
  · intro h
    obtain ⟨l,u,hl,hu,lo,hi⟩ := projection_corners w c hε
    have a := (abs_le.mp (h l hl)).1
    have b := (abs_le.mp (h u hu)).2
    rw [← le_sub_iff_add_le, abs_le]
    constructor <;> linarith only [a,b,lo,hi]
  · intro h r hr
    rw [← sub_add_sub_cancel (projection w r) (projection w c) z]
    exact (abs_add_le _ _).trans ((add_le_add (projection_bound w hr) le_rfl).trans
      ((add_comm _ _).trans_le h))

end Bounds

section Volume

variable {C E I : Type*} [MeasurableSpace E] [Fintype I]

/-- Projection to one constituent's seventeen conservation equations
in the order used by the conservative-to-thermal work identity. -/
def conservation (i : I) : Bulk.Equation → BulkRow I
  | .inl _ => .energy i
  | .inr (.inl j) => .momentum i j
  | .inr (.inr (.inl _)) => .mass i
  | .inr (.inr (.inr (.inl ja))) => .evolution i ja.1 ja.2
  | .inr (.inr (.inr (.inr a))) => .piola i a

theorem conservation_value (p : Flow C E I) (c : C) (x : X) (i : I) (e : Bulk.Equation) :
    bulkValue p c x (conservation i e) = (p.atPoint c x i).residuals e := by
  rcases e with _|_|_|_|_ <;> rfl

/-- No antisymmetry is assumed here. The symmetric part is the correction
to the drag-work identity. Self-interaction is included. -/
theorem pair_correction (R : I → I → Vec) (v : I → Vec) :
    -(∑ i, Bulk.dot (v i) (actionAt R i)) =
      dragAt R v + ∑ i, ∑ l, ∑ j, (-v i j/2) * (R i l j - (-R l i j)) := by
  have a (i : I) : Bulk.dot (v i) (actionAt R i) = ∑ l, ∑ j, v i j * R i l j := by
    simp only [Bulk.dot, actionAt, mul_sum]
    rw [sum_comm]
  have b : (∑ i, ∑ l, ∑ j, v l j * R i l j) = ∑ i, ∑ l, ∑ j, v i j * R l i j := by
    rw [sum_comm]
  have u (i l : I) (j : Axis) :
      (-v i j/2) * (R i l j - (-R l i j)) =
      -(v i j * R i l j)/2 - (v i j * R l i j)/2 := by ring
  simp only [a, dragAt, workAt, u, sub_mul, sum_sub_distrib, ← sum_div, sum_neg_distrib, b]
  ring

def bodyWeights (p : Flow C E I) (c : C) (x : X) : BulkRow I →₀ ℝ :=
  (∑ i, ∑ e : Bulk.Equation, Finsupp.single (conservation i e) ((p.atPoint c x i).weights e)) +
    Finsupp.single .exchange 1 +
    ∑ i, ∑ l, ∑ j, Finsupp.single (.reaction i l j) (-(p.atPoint c x i).velocity j / 2)

theorem body_work (p : Flow C E I) (c : C) (x : X) :
    projection (bodyWeights p c x) (bulkValue p c x) =
      p.volumeError c x + (∑ i, p.input c x i) +
      ∑ i, ∑ l, ∑ j, (-(p.atPoint c x i).velocity j / 2) *
        (p.transfer c x i l j - (-p.transfer c x l i j)) := by
  simp only [projection, bodyWeights, map_add, map_sum, Finsupp.linearCombination_single,
    smul_eq_mul, conservation_value, Flow.volumeError, Bulk.Point.defect_work, Bulk.work, one_mul]
  rfl

theorem body_projection (p : Flow C E I) (c : C) (x : X)
    (reg : ∀ i, (p.atPoint c x i).Regular) :
    ∑ i, (p.atPoint c x i).thermalRate =
      p.compression c x + p.drag c x + p.visc false c x + p.visc true c x +
        projection (bodyWeights p c x) (bulkValue p c x) := by
  have hv : (∑ i, (p.atPoint c x i).viscous) = p.visc false c x + p.visc true c x := by
    rw [Flow.visc, Flow.visc, General.loss, General.loss, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases p.solid c i <;> simp
  have e (i : I) : (p.atPoint c x i).energyInput = p.input c x i := rfl
  have f (i : I) : (p.atPoint c x i).force = actionAt (p.transfer c x) i := rfl
  have r := pair_correction (p.transfer c x) (fun i => (p.atPoint c x i).velocity)
  simp only [Bulk.Point.residual (reg _), e, f, sum_sub_distrib, sum_add_distrib, hv,
    body_work, Flow.volumeError, Flow.compression, Flow.drag]
  linarith only [r]

end Volume

section Surface

def throughWeights (p : Face.Pair) : FaceRow →₀ ℝ :=
  Finsupp.single (.through .density)
    (p.plus.thermal * (Face.dot p.plus.velocity p.normal - p.speed)) +
    (∑ j, Finsupp.single (.through (.velocity j))
      (p.minus.density * p.plus.thermal * p.normal j)) +
    Finsupp.single (.through .thermal) (p.minus.massFlux p.normal p.speed) +
    ∑ j, Finsupp.single (.through (.conduction j)) (p.normal j)

def waveWeights (p : Face.Pair) : FaceRow →₀ ℝ :=
  Finsupp.single (.wave .transport) p.plus.thermal + Finsupp.single (.wave .conduction) 1

theorem through_projection (p : Face.Pair) (h : p.mode = .through) :
    projection (throughWeights p) (faceValue p) =
      p.thermalJump - (p.compression + p.shock + p.slip) := by
  have e : (∑ j, p.minus.density * p.plus.thermal * p.normal j *
      (p.plus.velocity j - p.minus.velocity j)) =
      p.minus.density * p.plus.thermal *
        (Face.dot p.plus.velocity p.normal - Face.dot p.minus.velocity p.normal) := by
    rw [Face.dot, Face.dot, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have q : (∑ j, p.normal j * (p.plus.conduction j - p.minus.conduction j)) =
      Face.dot p.plus.conduction p.normal - Face.dot p.minus.conduction p.normal := by
    rw [Face.dot, Face.dot, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  simp only [projection, throughWeights, map_add, map_sum, Finsupp.linearCombination_single,
    smul_eq_mul, faceValue, h, traceValue, e, q, Face.Pair.thermalJump, Face.Pair.compression,
    Face.Pair.shock, Face.Pair.slip, Face.Trace.thermalFlux, Face.Trace.massFlux]
  ring

/-- Only mass transport and normal conduction remain after subtracting
reversible compression and shock heat, also away from exact transmission. -/
theorem wave_projection (p : Face.Pair) (f : ℝ → ℝ → ℝ) (h : p.mode = .wave f) :
    projection (waveWeights p) (faceValue p) =
      p.thermalJump - (p.compression + p.shock + p.slip) := by
  simp only [projection, waveWeights, map_add, Finsupp.linearCombination_single, smul_eq_mul,
    faceValue, h, waveValue, Face.Pair.massJump, Face.Pair.thermalJump, Face.Pair.compression,
    Face.Pair.shock, Face.Pair.slip, Face.Trace.thermalFlux]
  ring

def mechanicalEnergy (a : Face.Trace) :=
  a.stored + Face.dot a.velocity a.velocity / 2

def materialWeights (p : Face.Pair) (c f : ℝ) : FaceRow →₀ ℝ :=
  Finsupp.single (.material .total) 1 +
    Finsupp.single (.material .left) (p.minus.density * mechanicalEnergy p.minus - c) +
    Finsupp.single (.material .right) (c + f - p.plus.density * mechanicalEnergy p.plus) +
    Finsupp.single (.material .motion) (-f) +
    (∑ j, Finsupp.single (.material (.traction j)) (p.plus.velocity j - p.minus.velocity j)) +
    ∑ j, Finsupp.single (.material (.balance j)) (p.plus.velocity j)

theorem traction_remainder (p : Face.Pair) (k c f : ℝ) :
    (∑ j, (p.plus.velocity j - p.minus.velocity j) *
      (p.minus.traction p.normal j -
        (k * (p.plus.velocity j - p.minus.velocity j) + c * p.normal j))) +
    (∑ j, p.plus.velocity j *
      ((p.plus.traction p.normal j - p.minus.traction p.normal j) - f * p.normal j)) =
      Face.dot (p.plus.traction p.normal) p.plus.velocity -
      Face.dot (p.minus.traction p.normal) p.minus.velocity -
      k * Face.dot (p.plus.velocity - p.minus.velocity) (p.plus.velocity - p.minus.velocity) -
      c * (Face.dot p.plus.velocity p.normal - Face.dot p.minus.velocity p.normal) -
      f * Face.dot p.plus.velocity p.normal := by
  simp only [Face.dot, Pi.sub_apply, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem normal_power (n w : Vec) (f : ℝ) :
    Face.dot (fun j => f * n j) w = f * Face.dot w n := by
  simp only [Face.dot, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- Energy transmission, three kinematic rows, traction, and normal
traction balance contribute. These are the actual coefficients after
eliminating the reversible work of the moving interface. -/
theorem material_projection (p : Face.Pair) (k c f : ℝ) (w : Vec)
    (h : p.mode = .material k c f w) :
    projection (materialWeights p c f) (faceValue p) =
      p.thermalJump - (p.compression + p.shock + p.slip) := by
  simp only [projection, materialWeights, map_add, map_sum, Finsupp.linearCombination_single,
    smul_eq_mul, faceValue, h, materialValue, mechanicalEnergy, Face.Pair.energyJump,
    Face.Pair.thermalJump, Face.Pair.compression, Face.Pair.shock, Face.Pair.slip,
    Face.Trace.thermalFlux, Face.Trace.energyFlux, Face.Trace.massFlux, normal_power]
  rw [add_assoc, traction_remainder]
  ring

def faceWeights (p : Face.Pair) :=
  match p.mode with
  | .through => throughWeights p
  | .wave _ => waveWeights p
  | .material _ c f _ => materialWeights p c f

theorem face_projection (p : Face.Pair) :
    projection (faceWeights p) (faceValue p) =
      p.thermalJump - (p.compression + p.shock + p.slip) := by
  unfold faceWeights
  cases h : p.mode with
  | through => exact through_projection p h
  | wave f => exact wave_projection p f h
  | material k c f w => exact material_projection p k c f w h

end Surface

section Tested

variable {C E I : Type*} [MeasurableSpace E] [Fintype I]
  {p : Flow C E I} {s : Sites C E} {φ : Scalar}

/-- All test integrals use the same geometry and reconstructed state.
The coefficients do not change when a different residual array is used. -/
def bodyEstimate (p : Flow C E I) (y : Row C E I → ℝ) (c : C) (x : X) :=
  projection (bodyWeights p c x) (fun r => y (.body c x r))

def faceEstimate (p : Flow C E I) (y : Row C E I → ℝ) (z : E) :=
  ∑ i, projection (faceWeights (p.face z i)) (fun r => y (.face z i r))

def bodyRadius (p : Flow C E I) (ε : Row C E I → ℝ) (c : C) (x : X) :=
  width (bodyWeights p c x) (fun r => ε (.body c x r))

def faceRadius (p : Flow C E I) (ε : Row C E I → ℝ) (z : E) :=
  ∑ i, width (faceWeights (p.face z i)) (fun r => ε (.face z i r))

theorem body_estimate (p : Flow C E I) {c : C} {x : X} (hx : x ∈ s.bulk c)
    (reg : ∀ i, (p.atPoint c x i).Regular) :
    ∑ i, (p.atPoint c x i).thermalRate =
      p.compression c x + p.drag c x + p.visc false c x + p.visc true c x +
        bodyEstimate p (rows p s) c x := by
  simp only [bodyEstimate, rows_body p hx]
  exact body_projection p c x reg

theorem face_estimate (p : Flow C E I) {z : E} (hz : z ∈ s.sheet) :
    p.geo.jump (p.sumCurrent Bulk.Field.thermal) z =
      p.press z + p.shock z + p.slip z + faceEstimate p (rows p s) z := by
  simp only [faceEstimate, rows_face p hz, face_projection]
  exact face_error p z

theorem body_radius_bound {r y ε : Row C E I → ℝ} (h : Encloses r y ε)
    (p : Flow C E I) (c : C) (x : X) :
    |bodyEstimate p r c x - bodyEstimate p y c x| ≤ bodyRadius p ε c x :=
  projection_bound _ (fun j => h (.body c x j))

theorem face_radius_bound {r y ε : Row C E I → ℝ} (h : Encloses r y ε)
    (p : Flow C E I) (z : E) :
    |faceEstimate p r z - faceEstimate p y z| ≤ faceRadius p ε z := by
  rw [faceEstimate, faceEstimate, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => projection_bound _ (fun j => h (.face z i j))

variable [Fintype C]

def estimate (p : Flow C E I) (φ : Scalar) (y : Row C E I → ℝ) :=
  p.geo.body φ (bodyEstimate p y) + p.geo.sheet φ (faceEstimate p y)

def budget (p : Flow C E I) (φ : Scalar) (ε : Row C E I → ℝ) :=
  p.geo.body (fun x => |φ x|) (bodyRadius p ε) +
    p.geo.sheet (fun x => |φ x|) (faceRadius p ε)

/-- The actual projected errors are integrable without imposing
measurability of the masks. The full-measure hypotheses suffice. -/
theorem body_integrable (h : Domain p s) (t : Test p.geo.zone φ) (q : FiniteHeat p φ) :
    p.geo.bulkOK φ (bodyEstimate p (rows p s)) := by
  intro c
  have d : Continuous (divergence (p.sumCurrent Bulk.Field.thermal c)) :=
    continuous_finset_sum _ (fun k _ => dx_cont (sum_smooth p h.regular.thermal c k) k)
  have a : Integrable (fun x => divergence (p.sumCurrent Bulk.Field.thermal c) x * φ x)
      (volume.restrict (p.geo.cell c)) :=
    ((d.mul t.smooth.continuous).integrable_of_hasCompactSupport
      (μ := volume) t.compact.mul_left).restrict
  have b := (((q.compression c).add'' (q.drag c)).add'' (q.visc false c)).add'' (q.visc true c)
  apply (a.sub' b).congr
  filter_upwards [h.bulk_full c] with x hx
  have g : divergence (p.sumCurrent Bulk.Field.thermal c) x =
      p.compression c x + p.drag c x + p.visc false c x + p.visc true c x +
        bodyEstimate p (rows p s) c x :=
    (sum_rate p h.regular.thermal c x).trans (body_estimate p hx (fun i => (h.bulk c x hx i).1))
  rw [g]
  ring

theorem face_integrable (h : Domain p s) (t : Test p.geo.zone φ) (q : FiniteHeat p φ) :
    p.geo.areaOK φ (faceEstimate p (rows p s)) := by
  let J := p.sumCurrent Bulk.Field.thermal
  have a : Integrable (fun z => p.geo.jump J z * φ (p.geo.point z)) p.geo.surface := by
    have w := integrable_finset_sum univ (fun k _ =>
      h.geometry.finite k (fun c x => J c k x * φ x)
        (fun c => t.product (sum_smooth p h.regular.thermal c k)))
    apply w.congr
    filter_upwards with z
    simp only [Geometry.jump, normalFlux, Geometry.edge, Geometry.covector,
      ← sum_sub_distrib, sum_mul]
    exact sum_congr rfl fun k _ => by ring
  have b := (q.press.add'' q.shock).add'' q.slip
  apply (a.sub' b).congr
  filter_upwards [h.sheet_full] with z hz
  dsimp only [J]
  rw [face_estimate p hz]
  ring

theorem tested_action (h : Domain p s) (t : Test p.geo.zone φ) :
    p.growth φ + p.outflow φ =
      p.geo.body φ (fun c x => p.compression c x + p.drag c x + p.visc false c x +
        p.visc true c x + bodyEstimate p (rows p s) c x) +
      p.geo.sheet φ (fun z => p.press z + p.shock z + p.slip z + faceEstimate p (rows p s) z) := by
  rw [← split_action]
  refine weak_equation h.geometry t (sum_smooth p h.regular.thermal) ?_ ?_
  · intro c
    filter_upwards [h.bulk_full c] with x hx
    exact (sum_rate p h.regular.thermal c x).trans
      (body_estimate p hx (fun i => (h.bulk c x hx i).1))
  · filter_upwards [h.sheet_full] with z hz
    exact face_estimate p hz

theorem imbalance_exact (h : Domain p s) (t : Test p.geo.zone φ) (q : FiniteHeat p φ) :
    p.imbalance φ = estimate p φ (rows p s) := by
  have b : p.geo.body φ (fun c x => p.compression c x + p.drag c x + p.visc false c x +
        p.visc true c x + bodyEstimate p (rows p s) c x) =
      p.geo.body φ (fun c x => p.compression c x + p.drag c x + p.visc false c x +
        p.visc true c x) + p.geo.body φ (bodyEstimate p (rows p s)) := by
    simp only [Geometry.body, add_mul, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => integral_add
      ((((q.compression c).add'' (q.drag c)).add'' (q.visc false c)).add'' (q.visc true c))
      (body_integrable h t q c)
  have a : p.geo.sheet φ (fun z => p.press z + p.shock z + p.slip z +
        faceEstimate p (rows p s) z) =
      p.geo.sheet φ (fun z => p.press z + p.shock z + p.slip z) +
      p.geo.sheet φ (faceEstimate p (rows p s)) := by
    simp only [Geometry.sheet, add_mul]
    exact integral_add ((q.press.add'' q.shock).add'' q.slip) (face_integrable h t q)
  rw [Flow.imbalance, tested_action h t, b, a, bulk_integrals q, surface_integrals q,
    Flow.reversible, estimate]
  ring

/-- The five evaluated heat terms and three readout differences close
against the projections of the same bulk and interface residual array.
No nonnegativity of individual heat terms is asserted off a solution. -/
theorem projected_ledger (h : Domain p s) (t : Test p.geo.zone φ) (q : FiniteHeat p φ)
    (d : Readouts) :
    (∑ i, p.eight φ d i) + estimate p φ (rows p s) =
      d.stopped + p.outflow φ - p.reversible φ := by
  rw [← imbalance_exact h t q]
  simp [Flow.eight, Fin.sum_univ_succ, Flow.imbalance]
  ring

theorem weighted_difference {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {u v w ψ : S → ℝ}
    (b : ∀ a, |u a - v a| ≤ w a)
    (hu : Integrable (fun a => u a * ψ a) μ)
    (hv : Integrable (fun a => v a * ψ a) μ)
    (hw : Integrable (fun a => w a * |ψ a|) μ) :
    |(∫ a, u a * ψ a ∂μ) - ∫ a, v a * ψ a ∂μ| ≤ ∫ a, w a * |ψ a| ∂μ := by
  rw [← integral_sub hu hv]
  have h : Integrable (fun a => (u a - v a) * ψ a) μ := by
    simpa only [sub_mul] using hu.sub' hv
  simpa only [sub_mul] using weighted_bound (ψ := ψ)
    (Filter.Eventually.of_forall b) h hw

theorem estimates_close {r y ε : Row C E I → ℝ}
    (b : Encloses r y ε)
    (bv : p.geo.bulkOK φ (bodyEstimate p r))
    (av : p.geo.areaOK φ (faceEstimate p r))
    (bc : p.geo.bulkOK φ (bodyEstimate p y))
    (ac : p.geo.areaOK φ (faceEstimate p y))
    (bw : p.geo.bulkOK (fun x => |φ x|) (bodyRadius p ε))
    (aw : p.geo.areaOK (fun x => |φ x|) (faceRadius p ε)) :
    |estimate p φ r - estimate p φ y| ≤ budget p φ ε := by
  rw [estimate, estimate, budget, add_sub_add_comm]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Geometry.body, Geometry.body, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun c _ => weighted_difference (ψ := φ) (body_radius_bound b p c)
      (bv c) (bc c) (bw c)
  · exact weighted_difference (ψ := fun z => φ (p.geo.point z)) (face_radius_bound b p) av ac aw

/-- A posteriori enclosure from componentwise residual readings of an
actual field. No realization of independent row errors is needed. -/
theorem tested_enclosure (h : Domain p s) (t : Test p.geo.zone φ) (q : FiniteHeat p φ)
    {y ε : Row C E I → ℝ} (b : Encloses (rows p s) y ε)
    (bc : p.geo.bulkOK φ (bodyEstimate p y))
    (ac : p.geo.areaOK φ (faceEstimate p y))
    (bw : p.geo.bulkOK (fun x => |φ x|) (bodyRadius p ε))
    (aw : p.geo.areaOK (fun x => |φ x|) (faceRadius p ε)) :
    |p.imbalance φ - estimate p φ y| ≤ budget p φ ε := by
  rw [imbalance_exact h t q]
  exact estimates_close b (body_integrable h t q) (face_integrable h t q) bc ac bw aw

/-- When only absolute residual bounds are known, no integrability
checks for an estimated center are necessary. -/
theorem absolute_budget (h : Domain p s) (t : Test p.geo.zone φ) (q : FiniteHeat p φ)
    {ε : Row C E I → ℝ} (b : ∀ j, |rows p s j| ≤ ε j)
    (bw : p.geo.bulkOK (fun x => |φ x|) (bodyRadius p ε))
    (aw : p.geo.areaOK (fun x => |φ x|) (faceRadius p ε)) :
    |p.imbalance φ| ≤ budget p φ ε := by
  have u : Encloses (rows p s) 0 ε := by simpa [Encloses] using b
  have v : bodyEstimate p 0 = 0 := by
    funext c x
    simp [bodyEstimate, projection, Finsupp.linearCombination_apply, Finsupp.sum]
  have a : faceEstimate p 0 = 0 := by
    funext z
    simp [faceEstimate, projection, Finsupp.linearCombination_apply, Finsupp.sum]
  have bv : p.geo.bulkOK φ (bodyEstimate p 0) := by
    intro c
    simp [v]
  have av : p.geo.areaOK φ (faceEstimate p 0) := by simp [Geometry.areaOK, a]
  have e := tested_enclosure h t q u bv av bw aw
  simpa [estimate, v, a, Geometry.body, Geometry.sheet] using e

theorem corrected_accuracy (h : Domain p s) (t : Test p.geo.zone φ) (q : FiniteHeat p φ)
    {y ε : Row C E I → ℝ} (b : Encloses (rows p s) y ε)
    (bc : p.geo.bulkOK φ (bodyEstimate p y))
    (ac : p.geo.areaOK φ (faceEstimate p y))
    (bw : p.geo.bulkOK (fun x => |φ x|) (bodyRadius p ε))
    (aw : p.geo.areaOK (fun x => |φ x|) (faceRadius p ε)) (d : Readouts) :
    |(∑ i, p.eight φ d i) + estimate p φ y -
      (d.stopped + p.outflow φ - p.reversible φ)| ≤ budget p φ ε := by
  rw [← projected_ledger h t q d, add_sub_add_left_eq_sub, abs_sub_comm,
    ← imbalance_exact h t q]
  exact tested_enclosure h t q b bc ac bw aw

end Tested

section Sharp

variable {C E I : Type*} [MeasurableSpace E] [Fintype I]
  {p : Flow C E I} {φ : Scalar}

def testCorner (p : Flow C E I) (φ : Scalar) (y ε : Row C E I → ℝ) (σ : ℝ) : Row C E I → ℝ
  | .body c x j => corner (bodyWeights p c x)
      (fun r => y (.body c x r)) (fun r => ε (.body c x r)) (φ x) σ j
  | .face z i j => corner (faceWeights (p.face z i))
      (fun r => y (.face z i r)) (fun r => ε (.face z i r)) (φ (p.geo.point z)) σ j

theorem corner_enclosed (p : Flow C E I) (φ : Scalar) (y : Row C E I → ℝ)
    {ε : Row C E I → ℝ} (hε : ∀ j, 0 ≤ ε j) {σ : ℝ} (hs : |σ| ≤ 1) :
    Encloses (testCorner p φ y ε σ) y ε := by
  intro j
  cases j with
  | body c x r =>
    exact corner_inside (bodyWeights p c x) (fun a => y (.body c x a))
      (fun a => hε (.body c x a)) (φ x) hs r
  | face z i r =>
    exact corner_inside (faceWeights (p.face z i)) (fun a => y (.face z i a))
      (fun a => hε (.face z i a)) (φ (p.geo.point z)) hs r

theorem body_corner (p : Flow C E I) (φ : Scalar) (y ε : Row C E I → ℝ)
    (σ : ℝ) (c : C) (x : X) :
    bodyEstimate p (testCorner p φ y ε σ) c x * φ x =
      bodyEstimate p y c x * φ x + σ * (bodyRadius p ε c x * |φ x|) :=
  corner_value (bodyWeights p c x) (fun r => y (.body c x r))
    (fun r => ε (.body c x r)) (φ x) σ

theorem face_corner (p : Flow C E I) (φ : Scalar) (y ε : Row C E I → ℝ)
    (σ : ℝ) (z : E) :
    faceEstimate p (testCorner p φ y ε σ) z * φ (p.geo.point z) =
      faceEstimate p y z * φ (p.geo.point z) + σ * (faceRadius p ε z * |φ (p.geo.point z)|) := by
  simp only [faceEstimate, faceRadius, sum_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => corner_value (faceWeights (p.face z i))
    (fun r => y (.face z i r)) (fun r => ε (.face z i r)) (φ (p.geo.point z)) σ

variable [Fintype C]

theorem estimate_corner {y ε : Row C E I → ℝ} (σ : ℝ)
    (bc : p.geo.bulkOK φ (bodyEstimate p y))
    (ac : p.geo.areaOK φ (faceEstimate p y))
    (bw : p.geo.bulkOK (fun x => |φ x|) (bodyRadius p ε))
    (aw : p.geo.areaOK (fun x => |φ x|) (faceRadius p ε)) :
    let r := testCorner p φ y ε σ
    p.geo.bulkOK φ (bodyEstimate p r) ∧ p.geo.areaOK φ (faceEstimate p r) ∧
    estimate p φ r = estimate p φ y + σ * budget p φ ε := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro c
    simp only [body_corner]
    exact (bc c).add'' ((bw c).const_mul _)
  · unfold Geometry.areaOK
    simp only [face_corner]
    exact ac.add'' (aw.const_mul _)
  · have b : p.geo.body φ (bodyEstimate p (testCorner p φ y ε σ)) =
        p.geo.body φ (bodyEstimate p y) +
          σ * p.geo.body (fun x => |φ x|) (bodyRadius p ε) := by
      simp only [Geometry.body, body_corner, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      rw [integral_add (bc c) ((bw c).const_mul σ), integral_const_mul]
    have a : p.geo.sheet φ (faceEstimate p (testCorner p φ y ε σ)) =
        p.geo.sheet φ (faceEstimate p y) +
          σ * p.geo.sheet (fun x => |φ x|) (faceRadius p ε) := by
      simp only [Geometry.sheet, face_corner]
      rw [integral_add ac (aw.const_mul σ), integral_const_mul]
    rw [estimate, b, a, estimate, budget]
    ring

/-- Exact worst-case error for the integrated linear functional on
independent row intervals. Only projected integrability is needed, and the
test need not have a constant sign. This is not sharpness for PDE solutions. -/
theorem estimate_iff {y ε : Row C E I → ℝ} (hε : ∀ j, 0 ≤ ε j)
    (bc : p.geo.bulkOK φ (bodyEstimate p y))
    (ac : p.geo.areaOK φ (faceEstimate p y))
    (bw : p.geo.bulkOK (fun x => |φ x|) (bodyRadius p ε))
    (aw : p.geo.areaOK (fun x => |φ x|) (faceRadius p ε)) (z B : ℝ) :
    (∀ r, Encloses r y ε →
      p.geo.bulkOK φ (bodyEstimate p r) → p.geo.areaOK φ (faceEstimate p r) →
      |estimate p φ r - z| ≤ B) ↔ |estimate p φ y - z| + budget p φ ε ≤ B := by
  constructor
  · intro h
    have atSign (σ : ℝ) (hs : |σ| = 1) :
        |estimate p φ y + σ * budget p φ ε - z| ≤ B := by
      obtain ⟨b,a,v⟩ := estimate_corner σ bc ac bw aw
      rw [← v]
      exact h _ (corner_enclosed p φ y hε hs.le) b a
    have l := (abs_le.mp (atSign (-1) (by simp))).1
    have u := (abs_le.mp (atSign 1 (by simp))).2
    rw [← le_sub_iff_add_le, abs_le]
    constructor <;> linarith only [l,u]
  · intro h r hr br ar
    rw [← sub_add_sub_cancel (estimate p φ r) (estimate p φ y) z]
    exact (abs_add_le _ _).trans ((add_le_add (estimates_close hr br ar bc ac bw aw) le_rfl).trans
      ((add_comm _ _).trans_le h))

/-- Every intermediate value in the interval is realized by a single
array. The construction does not assert that this array is the residual
of a physical reconstruction. -/
theorem estimate_range {y ε : Row C E I → ℝ} (hε : ∀ j, 0 ≤ ε j)
    (bc : p.geo.bulkOK φ (bodyEstimate p y))
    (ac : p.geo.areaOK φ (faceEstimate p y))
    (bw : p.geo.bulkOK (fun x => |φ x|) (bodyRadius p ε))
    (aw : p.geo.areaOK (fun x => |φ x|) (faceRadius p ε)) (z : ℝ) :
    (∃ r, Encloses r y ε ∧ p.geo.bulkOK φ (bodyEstimate p r) ∧
      p.geo.areaOK φ (faceEstimate p r) ∧ estimate p φ r = z) ↔
      |z - estimate p φ y| ≤ budget p φ ε := by
  constructor
  · rintro ⟨r,hr,br,ar,rfl⟩
    exact estimates_close hr br ar bc ac bw aw
  · intro h
    rcases ((abs_nonneg _).trans h).eq_or_lt with hz | hp
    · refine ⟨y, ?_, bc, ac, (sub_eq_zero.mp (abs_nonpos_iff.mp (h.trans_eq hz.symm))).symm⟩
      intro j
      simpa only [sub_self, abs_zero] using hε j
    · let σ := (z - estimate p φ y) / budget p φ ε
      have hs : |σ| ≤ 1 := by
        unfold σ
        rwa [abs_div, abs_of_pos hp, div_le_one hp]
      obtain ⟨b,a,v⟩ := estimate_corner σ bc ac bw aw
      refine ⟨_, corner_enclosed p φ y hε hs, b, a, v.trans ?_⟩
      unfold σ
      rw [div_mul_cancel₀ _ hp.ne']
      ring

end Sharp

end Kasumi.Validation
#print axioms Kasumi.Validation.projection_sub
#print axioms Kasumi.Validation.projection_bound
#print axioms Kasumi.Validation.corner_inside
#print axioms Kasumi.Validation.corner_value
#print axioms Kasumi.Validation.projection_corners
#print axioms Kasumi.Validation.projection_iff
#print axioms Kasumi.Validation.conservation_value
#print axioms Kasumi.Validation.pair_correction
#print axioms Kasumi.Validation.body_work
#print axioms Kasumi.Validation.body_projection
#print axioms Kasumi.Validation.through_projection
#print axioms Kasumi.Validation.wave_projection
#print axioms Kasumi.Validation.traction_remainder
#print axioms Kasumi.Validation.normal_power
#print axioms Kasumi.Validation.material_projection
#print axioms Kasumi.Validation.face_projection
#print axioms Kasumi.Validation.body_estimate
#print axioms Kasumi.Validation.face_estimate
#print axioms Kasumi.Validation.body_radius_bound
#print axioms Kasumi.Validation.face_radius_bound
#print axioms Kasumi.Validation.body_integrable
#print axioms Kasumi.Validation.face_integrable
#print axioms Kasumi.Validation.tested_action
#print axioms Kasumi.Validation.imbalance_exact
#print axioms Kasumi.Validation.projected_ledger
#print axioms Kasumi.Validation.weighted_difference
#print axioms Kasumi.Validation.estimates_close
#print axioms Kasumi.Validation.tested_enclosure
#print axioms Kasumi.Validation.absolute_budget
#print axioms Kasumi.Validation.corrected_accuracy
#print axioms Kasumi.Validation.corner_enclosed
#print axioms Kasumi.Validation.body_corner
#print axioms Kasumi.Validation.face_corner
#print axioms Kasumi.Validation.estimate_corner
#print axioms Kasumi.Validation.estimate_iff
#print axioms Kasumi.Validation.estimate_range
