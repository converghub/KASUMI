import BuriedWeakEntropy

/-! An explicit polynomial weight with unit integral and zero endpoint traces. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
def weight (a b t : ℝ) := 6*(t-a)*(b-t)/(b-a)^3

variable {a b t : ℝ}

theorem weight_C1 (a b : ℝ) : ContDiff ℝ 1 (weight a b) :=
  (((contDiff_const.mul (contDiff_id.sub contDiff_const)).mul
    (contDiff_const.sub contDiff_id))).div_const _

theorem weight_zero (ht : t=a ∨ t=b) : weight a b t = 0 := by
  rcases ht with h|h <;> simp [weight,h]

theorem weight_nonnegative (ht : t ∈ Icc a b) : 0 ≤ weight a b t :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.1))
    (sub_nonneg.mpr ht.2)) (pow_nonneg (sub_nonneg.mpr (ht.1.trans ht.2)) _)

theorem weight_integral (h : a < b) : (∫ t in a..b, weight a b t) = 1 := by
  let W := fun t : ℝ => (3*(b-a)*(t-a)^2-2*(t-a)^3)/(b-a)^3
  have hd (t : ℝ) : HasDerivAt W (weight a b t) t := by
    have hs := (hasDerivAt_id' t).sub_const a
    unfold W weight
    convert ((((hs.pow 2).const_mul (3*(b-a))).sub ((hs.pow 3).const_mul 2)).div_const
      ((b-a)^3)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) ((weight_C1 a b).continuous.intervalIntegrable _ _)]
  have hab := sub_pos.mpr h
  unfold W
  field_simp
  ring

def OpenRect (B : Rect) := B.y₀ < B.y₁ ∧ B.z₀ < B.z₁

def shape (B : Rect) (t₀ t₁ t : ℝ) (u : Cross) :=
  weight t₀ t₁ t * weight B.y₀ B.y₁ u.1 * weight B.z₀ B.z₁ u.2

theorem shape_C1 (B : Rect) (t₀ t₁ : ℝ) :
    ContDiff ℝ 1 (fun q : Event => shape B t₀ t₁ q.1.1 q.2) :=
  (((weight_C1 t₀ t₁).comp (contDiff_fst.comp contDiff_fst)).mul
    ((weight_C1 _ _).comp (contDiff_fst.comp contDiff_snd))).mul
    ((weight_C1 _ _).comp (contDiff_snd.comp contDiff_snd))

theorem shape_integral {B : Rect} (hb : OpenRect B) (h : a < b) :
    (∫ t in a..b, across B (shape B a b t)) = 1 := by
  simp only [across,shape,intervalIntegral.integral_const_mul,weight_integral hb.2,
    weight_integral hb.1,weight_integral h,mul_one]

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.weight_C1
#print axioms Kasumi.BuriedWeak.weight_zero
#print axioms Kasumi.BuriedWeak.weight_nonnegative
#print axioms Kasumi.BuriedWeak.weight_integral
#print axioms Kasumi.BuriedWeak.shape_C1
#print axioms Kasumi.BuriedWeak.shape_integral
