import ImpactCylinderRimDiamonds

/-! Both physical parameters vary monotonically along the steep edges
of the data diamond. The circular strip entails the needed aspect ratio. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Rim (Arc)
variable {d : Arc} {h T L ε : ℝ} {x y : Quartet}

theorem steep_ratio (hh : 0 < h) (hx : AdmissibleData d T h L x) : 3*x 3 < x 2 := by
  have hb := hx.side
  have ha := hb.trans hx.main
  have hm := hx.lower
  rw [recoveredRadius,lt_div_iff₀ (by positivity)] at hm
  by_contra! hn
  have hq := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.main.le) (sub_nonpos.mpr hn)
  nlinarith only [hm,mul_nonpos_of_nonneg_of_nonpos hh.le hq,
    mul_pos hh (sq_pos_of_pos hb)]

theorem tension_monotone {A B p q : ℝ} (hb : 0 < B) (hA : 3*B ≤ A)
    (hq : 0 < q) (hs : q ≤ B) (hp : A-p ≤ B-q) :
    (A^2+B^2)*q ≤ (p^2+q^2)*B := by
  have h₁ : 0 ≤ A-B+q := by linarith
  have h₂ : A-B+q ≤ p := by linarith
  have h₃ : 0 ≤ (A-B)^2-2*B*q := by
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hs),
      sq_le_sq₀ (by positivity : 0 ≤ 2*B) (by linarith : 0 ≤ A-B) |>.mpr (by linarith)]
  have h₄ := mul_nonneg (sub_nonneg.mpr hs) h₃
  have h₅ := mul_le_mul_of_nonneg_right (sq_le_sq₀ h₁ (h₁.trans h₂) |>.mpr h₂) hb.le
  linarith only [h₄,h₅]

theorem radius_monotone {A B p q : ℝ} (hb : 0 < B) (hA : B ≤ A)
    (hq : 0 < q) (hs : q ≤ B) (hp : A-p ≤ B-q) :
    (A^2+B^2)*p*q ≤ (p^2+q^2)*A*B := by
  have h₁ : A*q ≤ p*B := by
    nlinarith [mul_le_mul_of_nonneg_right hp hb.le,mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hs)]
  have h₂ : B*q ≤ p*A := mul_le_mul (show B ≤ A from hA)
    (by linarith : q ≤ p) hq.le (hb.le.trans hA) |>.trans_eq (mul_comm _ _)
  linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

theorem joint_order (hh : 0 < h) (hT : 0 < T) (hx : AdmissibleData d T h L x)
    (hy : AdmissibleData d T h L y) (hs : y 3 ≤ x 3) (hp : x 2-y 2 ≤ x 3-y 3) :
    recoveredRadius h x ≤ recoveredRadius h y ∧
    recoveredTension T x ≤ recoveredTension T y := by
  have hb := hx.side
  have ha := hb.trans hx.main
  have hq := hy.side
  have hA := hq.trans hy.main
  constructor
  · rw [recoveredRadius,recoveredRadius,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (radius_monotone hb hx.main.le hq hs hp) hh.le]
  rw [recoveredTension,recoveredTension,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (tension_monotone hb (steep_ratio hh hx).le hq hs hp) hT.le]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.steep_ratio
#print axioms Kasumi.Impact.Atlas.Cylinder.tension_monotone
#print axioms Kasumi.Impact.Atlas.Cylinder.radius_monotone
#print axioms Kasumi.Impact.Atlas.Cylinder.joint_order
