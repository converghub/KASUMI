import ImpactWedgeGeometry

/-! Physical traces and lateral fluxes. The two moving faces are integrated
against time and transverse area, so the speed enters through the current. -/
noncomputable section
namespace Kasumi.Impact.Wedge
open Coupled MeasureTheory Finset

def location (L : Line) (y : Vec) : X := ![y 0,pos L (y 0),y 1,y 2]

def face (a b : ℝ) (L : Line) (C : Current) :=
  ∫ y in footprint a b, through C L.s (location L y)

def slice (t l r : ℝ) (C : Current) :=
  ∫ y : Vec in Set.Icc 0 1, (r-l) * C 0 ![t,l+(r-l)*y 0,y 1,y 2]

/-- A transverse wall at coordinate v, parametrized by time, normal
fraction and the remaining transverse coordinate. -/
def side (a b : ℝ) (l r : Line) (C : Current) (k : Slot) (v : ℝ) :=
  ∫ y in footprint a b, width l r (y 0) * C k (chart l r (k.insertNth v y))

def walls (a b : ℝ) (l r : Line) (C : Current) :=
  (side a b l r C 2 1 - side a b l r C 2 0) +
  (side a b l r C 3 1 - side a b l r C 3 0)

def test (φ : Scalar) (C : Current) : Current := fun i z => φ z * C i z
def work (φ : Scalar) (C : Current) : Scalar := fun z => ∑ i, C i z * dx i φ z
def Vanishes (φ : Scalar) : Prop :=
  ∀ z : X, z 2 = 0 ∨ z 2 = 1 ∨ z 3 = 0 ∨ z 3 = 1 → φ z = 0

variable {a b Q : ℝ} {l r L : Line} {C D : Current} {φ : Scalar}

theorem location_cont (L : Line) : Continuous (location L) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_const.add (continuous_const.mul (continuous_apply 0))
  · exact continuous_apply 1
  · exact continuous_apply 2

theorem trace_integrable (a b : ℝ) (L : Line) (hc : ∀ k, ContDiff ℝ 1 (C k)) :
    IntegrableOn (fun y => through C L.s (location L y)) (footprint a b) volume :=
  (((hc 1).continuous.sub (continuous_const.mul (hc 0).continuous)).comp
    (location_cont L)).integrableOn_Icc

theorem face_congr (h : ∀ z : X, z 1 = pos L (z 0) →
    through C L.s z = through D L.s z) : face a b L C = face a b L D :=
  integral_congr_ae (Filter.Eventually.of_forall fun y => h (location L y) rfl)

theorem face_sub_const (hab : a ≤ b) (hc : ∀ k, ContDiff ℝ 1 (C k))
    (hd : ∀ k, ContDiff ℝ 1 (D k))
    (h : ∀ z : X, z 1 = pos L (z 0) → through C L.s z - through D L.s z = Q) :
    face a b L C - face a b L D = (b-a)*Q := by
  have e (y : Vec) := h (location L y) rfl
  unfold face
  rw [←integral_sub (trace_integrable a b L hc) (trace_integrable a b L hd)]
  simp_rw [e]
  simp [footprint,Measure.real,Real.volume_Icc_pi,Fin.prod_univ_three,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

theorem slice_zero (t v : ℝ) (C : Current) : slice t v v C = 0 := by
  simp [slice]

theorem through_test (φ : Scalar) (C : Current) (s : ℝ) (z : X) :
    through (test φ C) s z = φ z * through C s z := by
  unfold through test
  ring

theorem face_test_congr (h : ∀ z : X, z 1 = pos L (z 0) →
    through C L.s z = through D L.s z) :
    face a b L (test φ C) = face a b L (test φ D) := by
  apply face_congr
  intro z hz
  rw [through_test,through_test,h z hz]

theorem test_contDiff (hc : ∀ k, ContDiff ℝ 1 (C k)) (hp : ContDiff ℝ 1 φ) :
    ∀ k, ContDiff ℝ 1 (test φ C k) := fun k => hp.mul (hc k)

theorem test_rate (hc : ∀ k, ContDiff ℝ 1 (C k)) (hp : ContDiff ℝ 1 φ) (z : X) :
    divergence (test φ C) z = φ z * divergence C z + work φ C z := by
  have h (i : Slot) : dx i (test φ C i) z = φ z * dx i (C i) z + C i z * dx i φ z :=
    Chart.product (hp.differentiable le_rfl z) ((hc i).differentiable le_rfl z) i
  simp only [divergence,work,h,sum_add_distrib,mul_sum]

theorem walls_zero (h : Vanishes φ) : walls a b l r (test φ C) = 0 := by
  have zero (k : Slot) (v : ℝ) (hk : k = 2 ∨ k = 3) (hv : v = 0 ∨ v = 1) :
      side a b l r (test φ C) k v = 0 := by
    have hz (y : Vec) : φ (chart l r (k.insertNth v y)) = 0 := by
      apply h
      rcases hk with rfl|rfl <;> rcases hv with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    simp [side,test,hz]
  rw [walls,zero 2 1 (.inl rfl) (.inr rfl),zero 2 0 (.inl rfl) (.inl rfl),
    zero 3 1 (.inr rfl) (.inr rfl),zero 3 0 (.inr rfl) (.inl rfl)]
  simp

end Kasumi.Impact.Wedge
#print axioms Kasumi.Impact.Wedge.location_cont
#print axioms Kasumi.Impact.Wedge.trace_integrable
#print axioms Kasumi.Impact.Wedge.face_congr
#print axioms Kasumi.Impact.Wedge.face_sub_const
#print axioms Kasumi.Impact.Wedge.slice_zero
#print axioms Kasumi.Impact.Wedge.through_test
#print axioms Kasumi.Impact.Wedge.face_test_congr
#print axioms Kasumi.Impact.Wedge.test_contDiff
#print axioms Kasumi.Impact.Wedge.test_rate
#print axioms Kasumi.Impact.Wedge.walls_zero
