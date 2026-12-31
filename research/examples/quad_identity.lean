import wave_report
import quad_cube_bounded

/-! Reconstruct the eight tested entries from three bulk and two face integrals. -/
noncomputable section

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

abbrev cut : Fin 4 := 1

def height (s : ℝ) (y : Vec) := s*y 0

def sample (s : ℝ) (v : Bool → Scalar) :=
  Quadrature.Graph.piece (n:=3) cut (height s) (v false) (v true)

def face (s : ℝ) (y : Vec) : X := ![y 0,s*y 0,y 1,y 2]

def sheetHeat (s Y Z x : ℝ) (φ : Scalar) (y : Vec) :=
  heat x * amplitude (-Z*y 1+Y*y 2) x * φ (face s y)

def sheetSlip (s : ℝ) (φ : Scalar) (y : Vec) := 2 * φ (face s y)

def bodyDrag (Y Z b a x : ℝ) (φ : Scalar) (c : Bool) (p : X) :=
  (independent b a p + network x (offset (wave x) Y Z c p))*φ p

def bodyEnergy (M b a x : ℝ) (φ : Scalar) (c : Bool) (p : X) :=
  energy M b a x c p * dx 0 φ p

/-- Five integrals suffice. The fifth enters with a plus sign because growth
already carries the minus sign from the time derivative of the test. -/
def totals {K : Type*} [Field K] (b a s t m : K) (v : Fin 5 → K) : Fin 8 → K :=
  ![v 0,v 1,(2+2*b^2)*v 2,(2*b^2+4*a^2)*v 2,v 3,
    s+v 4,t-s,m-t]

def exact (M Y Z b a x : ℝ) (φ : Scalar) : Fin 5 → ℝ :=
  ![∫ y, sheetHeat (M-x) Y Z x φ y,
    ∫ p, sample (M-x) (bodyDrag Y Z b a x φ) p,
    ∫ p, φ p,
    ∫ y, sheetSlip (M-x) φ y,
    ∫ p, sample (M-x) (bodyEnergy M b a x φ) p]

variable {M Y Z b a x R B D : ℝ} {φ : Scalar}

theorem proj_zero (p : X) : Quadrature.Graph.proj (n:=3) cut p 0 = p 0 := rfl

theorem face_eq (M : ℝ) (hx : 1 < x) (y : Vec) :
    Heating.point M x y = face (M-x) y := by
  unfold Heating.point shape
  rw [wave_Q hx]
  funext i
  fin_cases i <;> rfl

theorem sample_value (hx : 1 < x) (v : Bool → Scalar) (p : X) (c : Bool)
    (h : p ∈ (shape M x).cell c) :
    sample (M-x) v p = v c p := by
  unfold sample Quadrature.Graph.piece height
  rw [proj_zero]
  cases c
  · change 0 < (-1:ℝ)*(p 1 - (M-(wave x).Q)*p 0) at h
    rw [wave_Q hx] at h
    exact if_pos (show p 1 ≤ (M-x)*p 0 by linarith)
  · change 0 < (1:ℝ)*(p 1 - (M-(wave x).Q)*p 0) at h
    rw [wave_Q hx] at h
    exact if_neg (show ¬p 1 ≤ (M-x)*p 0 by linarith)

theorem body_value (M : ℝ) (hx : 1 < x) (t : Test univ φ)
    (v : Bool → Scalar) (hc : ∀ c, Continuous (v c))
    (hs : ∀ c p, p ∉ tsupport φ → v c p = 0) :
    (∑ c, ∫ p in (shape M x).cell c, v c p) =
      ∫ p, sample (M-x) v p := by
  have hw : IsCompact (tsupport φ) := t.compact
  have ha : Represents (tsupport φ) (shape M x).cell ((chart M hw).pattern x) :=
    classified M 0 0 hw hx 0 0
  have hz : ∀ p ∉ tsupport φ, sample (M-x) v p = 0 := by
    intro p h
    unfold sample Quadrature.Graph.piece
    split <;> exact hs _ _ h
  rw [← (assemble_integral M hw x v hc hs).2,← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine integral_congr_ae ?_
  filter_upwards [ha.cover] with p hp
  obtain ⟨c,hc'⟩ := hp.exists
  rw [assemble_eq (U:=v) hp hc',sample_value hx v _ c hc']

theorem window_zero (h : tsupport φ ⊆ closedBall (0:X) R) {p : X}
    (hp : p ∉ closedBall (0:X) R) : φ p = 0 := by
  by_contra hv
  exact hp (h (subset_tsupport φ hv))

theorem face_zero (M : ℝ) (hx : 1 < x) (hR : 0 ≤ R)
    (h : tsupport φ ⊆ closedBall (0:X) R) {y : Vec}
    (hy : y ∉ closedBall (0:Vec) R) : φ (face (M-x) y) = 0 := by
  rw [← face_eq M hx]
  by_contra hv
  apply hy
  apply footprint_box hR h
  exact ⟨_,subset_tsupport φ hv, Heating.project M x y⟩

theorem dx_zero {p : X} (hp : p ∉ tsupport φ) : dx 0 φ p = 0 := by
  by_contra hh
  exact hp (derivative_support _ _ hh)

theorem test_dx (t : Test univ φ) : Continuous (dx 0 φ) :=
  (t.smooth.continuous_fderiv le_rfl).clm_apply continuous_const

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

variable {M Y Z b a x R B D : ℝ} {φ : Scalar}

theorem drag_value (M Y Z b a : ℝ) (hx : 1 < x) (t : Test univ φ) :
    (field M Y Z b a x).geo.body φ (field M Y Z b a x).drag =
    ∫ p, sample (M-x) (bodyDrag Y Z b a x φ) p := by
  have e (c : Bool) :
      bodyDrag Y Z b a x φ c = fun p => (field M Y Z b a x).drag c p * φ p := by
    funext p
    rw [bodyDrag,drag_density,wave_Q hx]
  have h (c : Bool) : Continuous ((field M Y Z b a x).drag c) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    exact (drag_smooth M Y Z b a (x,p) hx c).continuousAt.comp
      (show ContinuousAt (fun p : X => (x,p)) p from continuousAt_const.prodMk_nhds continuousAt_id)
  have g (c : Bool) (p : X) (hp : p ∉ tsupport φ) : bodyDrag Y Z b a x φ c p = 0 := by
    have k : φ p = 0 := by
      by_contra hh
      exact hp (subset_tsupport φ hh)
    rw [bodyDrag,k,mul_zero]
  have f (c : Bool) : Continuous (bodyDrag Y Z b a x φ c) := by
    rw [e]
    exact (h c).mul t.smooth.continuous
  rw [← body_value M hx t _ f g]
  simp only [e]
  rfl

theorem energy_value (M Y Z b a : ℝ) (hx : 1 < x) (t : Test univ φ) :
    (field M Y Z b a x).growth φ =
    -(∫ p, sample (M-x) (bodyEnergy M b a x φ) p) := by
  have f (c : Bool) : Continuous (bodyEnergy M b a x φ c) :=
    (energy_continuous M b a x c).mul (test_dx t)
  have g (c : Bool) (p : X) (hp : p ∉ tsupport φ) : bodyEnergy M b a x φ c p = 0 := by
    rw [bodyEnergy,dx_zero hp,mul_zero]
  rw [growth_eq M Y Z b a hx,← body_value M hx t _ f g]
  rfl

theorem shock_value (M Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x) (φ : Scalar) :
    (field M Y Z b a x).geo.sheet φ (field M Y Z b a x).shock =
      ∫ y, sheetHeat (M-x) Y Z x φ y := by
  change (shape M x).sheet φ _ = _
  rw [Geometry.sheet, show (shape M x).surface = volume from Shock.plane_surface _]
  congr 1
  funext y
  change _ * φ (Heating.point M x y) = _
  rw [shock_law M Y Z hb ha hx,face_eq M hx]
  rfl

theorem slip_value (M Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x) (φ : Scalar) :
    (field M Y Z b a x).geo.sheet φ (field M Y Z b a x).slip =
      ∫ y, sheetSlip (M-x) φ y := by
  change (shape M x).sheet φ _ = _
  rw [Geometry.sheet, show (shape M x).surface = volume from Shock.plane_surface _]
  congr 1
  funext y
  change _ * φ (Heating.point M x y) = _
  rw [slip_density M Y Z hb ha,face_eq M hx]
  rfl

/-- Both smooth extensions are used for the bulk. The common plane has zero
four-volume while its two surface terms are retained. -/
theorem canonical (M Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x)
    (t : Test univ φ) (d : Readouts) :
    (field M Y Z b a x).eight φ d =
      totals b a d.space d.time d.stopped (exact M Y Z b a x φ) := by
  rw [Flow.eight,shock_value M Y Z hb ha hx,drag_value M Y Z b a hx t,
    visc_eq M Y Z hb ha hx t,visc_eq M Y Z hb ha hx t,slip_value M Y Z hb ha hx,
    energy_value M Y Z b a hx t,sub_neg_eq_add]
  rfl

theorem closed (M Y Z : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x) (t : Test univ φ)
    (d : Readouts) {δ : ℝ} {p : Active.Mixed}
    (hp : Onset.Closed (wave x) M Y Z b a δ p) :
    p.eight φ d = totals b a d.space d.time d.stopped (exact M Y Z b a x φ) := by
  rw [← canonical M Y Z hb ha hx t]
  exact same_eight M Y Z hb ha hp φ d

end Kasumi.Drive.Measurement

end

#print axioms Kasumi.Drive.Measurement.proj_zero
#print axioms Kasumi.Drive.Measurement.face_eq
#print axioms Kasumi.Drive.Measurement.sample_value
#print axioms Kasumi.Drive.Measurement.body_value
#print axioms Kasumi.Drive.Measurement.window_zero
#print axioms Kasumi.Drive.Measurement.face_zero
#print axioms Kasumi.Drive.Measurement.dx_zero
#print axioms Kasumi.Drive.Measurement.test_dx
#print axioms Kasumi.Drive.Measurement.drag_value
#print axioms Kasumi.Drive.Measurement.energy_value
#print axioms Kasumi.Drive.Measurement.shock_value
#print axioms Kasumi.Drive.Measurement.slip_value
#print axioms Kasumi.Drive.Measurement.canonical
#print axioms Kasumi.Drive.Measurement.closed
