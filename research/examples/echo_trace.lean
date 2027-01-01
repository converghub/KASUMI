import echo_mechanics
import echo_drive

/-! Invert the compressed side before truncating at the shock. This
extension is used only to differentiate the physical left trace. -/
noncomputable section
namespace Kasumi.Echo
open Set Filter MeasureTheory Kasumi.Bath

def continued (a : Signal) (t x : ℝ) := x + travel a t x

theorem continued_lower (a : Signal) (t : ℝ) {x y : ℝ} (h : x ≤ y) :
    5/8 * (y-x) ≤ continued a t y - continued a t x := by
  have ha := (primitive_increment a (sub_le_sub (le_refl t) h)).2
  have hb := back_monotone a (add_le_add (le_refl t) h)
  have hc : max 0 y - max 0 x ≤ y-x := by
    rcases le_total y 0 with hy | hy
    · rw [max_eq_left hy,max_eq_left (h.trans hy),sub_self]
      exact sub_nonneg.mpr h
    · rw [max_eq_right hy]
      exact sub_le_sub le_rfl (le_max_right _ _)
  unfold continued travel offset
  linarith only [ha,hb,hc]

theorem continued_strict (a : Signal) (t : ℝ) : StrictMono (continued a t) := by
  intro x y h
  exact sub_pos.mp ((mul_pos (by norm_num) (sub_pos.mpr h)).trans_le (continued_lower a t h.le))

theorem continued_onto (a : Signal) (t : ℝ) : Function.Surjective (continued a t) := by
  have hp : Continuous (primitive a) :=
    continuous_iff_continuousAt.mpr fun s => (primitive_deriv a s).continuousAt
  have hb : Continuous (back a) :=
    continuous_iff_continuousAt.mpr fun s => (back_deriv a s).continuousAt
  have hc : Continuous (continued a t) := by unfold continued travel; fun_prop
  intro y
  let r := 2 * |y - continued a t 0|
  have hr : 0 ≤ r := by unfold r; positivity
  have h₁ := continued_lower a t (neg_nonpos.mpr hr)
  have h₂ := continued_lower a t hr
  have hy : y ∈ Icc (continued a t (-r)) (continued a t r) := by
    have hu := le_abs_self (y-continued a t 0)
    have hl := neg_le_abs (y-continued a t 0)
    unfold r at *
    constructor <;> linarith only [h₁,h₂,hu,hl,hr]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (neg_le_self hr) hc.continuousOn hy
  exact ⟨x,hx⟩

theorem continued_inverse_cont (a : Signal) (t : ℝ) :
    Continuous (Function.invFun (continued a t)) := by
  let f := continued a t
  let g := Function.invFun f
  have hg (y : ℝ) : f (g y) = y := Function.rightInverse_invFun (continued_onto a t) y
  have hh (x y : ℝ) (hx : x ≤ y) : g y - g x ≤ 2*(y-x) := by
    have h : g x ≤ g y := (continued_strict a t).le_iff_le.mp (by
      change f (g x) ≤ f (g y)
      rwa [hg,hg])
    have hk : 5/8 * (g y-g x) ≤ f (g y)-f (g x) := continued_lower a t h
    rw [hg,hg] at hk
    linarith only [hk,hx]
  refine LipschitzWith.continuous (K := 2) (lipschitzWith_iff_dist_le_mul.mpr ?_)
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  change |g x-g y| ≤ (↑(2 : NNReal) : ℝ) * |x-y|
  push_cast
  apply abs_le.mpr
  constructor <;> rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hh x y h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hk : g y ≤ g x := (continued_strict a t).le_iff_le.mp (by
      change f (g y) ≤ f (g x)
      rwa [hg,hg])
    linarith only [hk,h]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hk : g x ≤ g y := (continued_strict a t).le_iff_le.mp (by
      change f (g x) ≤ f (g y)
      rwa [hg,hg])
    linarith only [hk,h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hh y x h

theorem compression_factor (a : Signal) (t : ℝ) :
    1 - squeeze (a.a (foot a 1 t)) ∈ Ioo (0:ℝ) 1 := by
  have ha := a.range (foot a 1 t)
  have he := echo_range ha
  unfold squeeze offset load
  unfold offset
  constructor <;> linarith only [ha.1,ha.2,he.1,he.2]

theorem continued_inverse_deriv (a : Signal) {t : ℝ} (ht : 0 < front a t) (h₀ : 0 ≤ t) :
    HasDerivAt (Function.invFun (continued a t))
      (1 - squeeze (a.a (foot a 1 t)))⁻¹ (front a t) := by
  have hg : continued a t (front a t) = front a t := by
    rw [continued,travel_front a h₀,add_zero]
  have hfix : Function.invFun (continued a t) (front a t) = front a t :=
    (continued_strict a t).injective
      ((Function.rightInverse_invFun (continued_onto a t) _).trans hg.symm)
  have hd : HasDerivAt (continued a t) (1-squeeze (a.a (foot a 1 t))) (front a t) := by
    apply ((hasDerivAt_id' _).add (travel_space a t ht.ne')).congr_deriv
    rw [if_pos ht,stress,inc,ret,incident_front,return_front,squeeze]
    ring
  refine HasDerivAt.of_local_left_inverse (continued_inverse_cont a t).continuousAt
    ?_ (compression_factor a t).1.ne' (Eventually.of_forall
      (fun y => Function.rightInverse_invFun (continued_onto a t) y))
  rwa [hfix]

end Kasumi.Echo
end
#print axioms Kasumi.Echo.continued_lower
#print axioms Kasumi.Echo.continued_strict
#print axioms Kasumi.Echo.continued_onto
#print axioms Kasumi.Echo.continued_inverse_cont
#print axioms Kasumi.Echo.compression_factor
#print axioms Kasumi.Echo.continued_inverse_deriv
