import ImpactGridBoxQuality

/-!
Relative widths use the smaller absolute endpoint. Denominator uncertainty is
retained when combining two such bounds.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

variable {A B : Box} {a b e f : ℚ}

theorem width_neg (A : Box) : width (neg A) = width A := by
  simp only [width,neg]
  ring

theorem width_sub (A B : Box) : width (sub A B) = width A + width B := by
  simp only [width,sub]
  ring

theorem point_width (q : ℚ) : width (point q) = 0 := sub_self _

theorem narrow (a b : ℚ) (A : Box) : width (restrict a b A) ≤ width A :=
  sub_le_sub (min_le_right _ _) (le_max_right _ _)

theorem point_mul_width (q : ℚ) (A : Box) (h : A.lo ≤ A.hi) :
    width (mul (point q) A) = |q| * width A := by
  simp only [width,mul,point,min_self,max_self]
  rcases le_total 0 q with hp|hp
  · have he := mul_le_mul_of_nonneg_left h hp
    rw [max_eq_right he,min_eq_left he,abs_of_nonneg hp,mul_sub]
  have he := mul_le_mul_of_nonpos_left h hp
  rw [max_eq_left he,min_eq_right he,abs_of_nonpos hp,neg_mul,mul_sub,neg_sub]

theorem unit_mul_width (ha : 0 ≤ A.lo) (hb : 0 ≤ B.lo) (ha' : A.hi ≤ 1) (hb' : B.hi ≤ 1)
    (hu : A.lo ≤ A.hi) (hv : B.lo ≤ B.hi) :
    width (mul A B) ≤ width A + width B := by
  rw [mul_ends ha hb hu hv]
  simp only [width]
  have hx := mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hu)
  have hy := mul_le_mul_of_nonneg_right (hu.trans ha') (sub_nonneg.mpr hv)
  linarith only [hx,hy]

def compound (a b : ℚ) := (1+a)*(1+b)-1

theorem quotient_width (ha : 0 ≤ A.lo) (hb : 0 < B.lo) (hv : B.lo ≤ B.hi)
    (he : 0 ≤ e) (hw : width A ≤ e*A.lo) (hz : width B ≤ f*B.lo) :
    width (quotient A B) ≤ compound e f * (quotient A B).lo := by
  have huu : A.hi ≤ (1+e)*A.lo := by unfold width at hw; linarith only [hw]
  have hvv : B.hi ≤ (1+f)*B.lo := by unfold width at hz; linarith only [hz]
  have hu := mul_le_mul huu hvv (hb.le.trans hv) (mul_nonneg (by positivity) ha)
  simp only [width,quotient,compound]
  rw [sub_le_iff_le_add,←add_one_mul,sub_add_cancel,←mul_div_assoc,
    div_le_div_iff₀ hb (hb.trans_le hv)]
  linarith only [hu]

theorem point_div_width (hb : 0 < B.lo) (hv : B.lo ≤ B.hi) (ha : 0 ≤ a)
    (hw : width B ≤ f*B.lo) :
    width (quotient (point a) B) ≤ f*(quotient (point a) B).lo := by
  simpa [compound] using quotient_width (A:=point a) ha hb hv
    (le_rfl : (0:ℚ) ≤ 0) (by simp [point_width]) hw

theorem scaled_width (ha : 0 ≤ a) (hu : width A ≤ a*A.lo) (hb : A.lo ≤ 1) :
    width A ≤ a := hu.trans (mul_le_of_le_one_right ha hb)

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.width_neg
#print axioms Kasumi.Impact.Port.GridBox.width_sub
#print axioms Kasumi.Impact.Port.GridBox.point_width
#print axioms Kasumi.Impact.Port.GridBox.narrow
#print axioms Kasumi.Impact.Port.GridBox.point_mul_width
#print axioms Kasumi.Impact.Port.GridBox.unit_mul_width
#print axioms Kasumi.Impact.Port.GridBox.quotient_width
#print axioms Kasumi.Impact.Port.GridBox.point_div_width
#print axioms Kasumi.Impact.Port.GridBox.scaled_width
