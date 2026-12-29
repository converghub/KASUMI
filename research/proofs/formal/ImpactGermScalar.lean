import ImpactInterfaceIdentify
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth increasing change of the energy coordinate, supported in
a prescribed interval. The positive slope of an affine core keeps the
derivative strictly positive even in the transition regions. -/
noncomputable section
namespace Kasumi.Impact.Interface.Germ
open Filter Real
open scoped Topology ContDiff

theorem glue_mono : Monotone expNegInvGlue := by
  intro x y h
  rcases le_or_gt x 0 with h0 | h0
  · rw [expNegInvGlue.zero_of_nonpos h0]
    exact expNegInvGlue.nonneg _
  simp only [expNegInvGlue,if_neg h0.not_le,if_neg (h0.trans_le h).not_le]
  exact Real.exp_le_exp.mpr (neg_le_neg (inv_anti₀ h0 h))

theorem transition_mono : Monotone smoothTransition := by
  intro x y h
  rw [smoothTransition,smoothTransition,
    div_le_div_iff₀ (smoothTransition.pos_denom x) (smoothTransition.pos_denom y)]
  have hm := mul_le_mul (glue_mono h) (glue_mono (sub_le_sub_left h 1))
    (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
  linarith only [hm]

theorem slope_sign {f : ℝ → ℝ} {x d : ℝ} (hm : Monotone f) (hd : HasDerivAt f d x) :
    0 ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd)
  refine Eventually.of_forall fun y => ?_
  rw [slope_def_field]
  rcases le_total x y with h|h
  · exact div_nonneg (sub_nonneg.mpr (hm h)) (sub_nonneg.mpr h)
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm h)) (sub_nonpos.mpr h)

def tail (w W : ℝ) (f : ℝ → ℝ) (y : ℝ) := smoothTransition ((y-w)/(W-w)) * f y

variable {w W : ℝ} {f : ℝ → ℝ}

theorem tail_zero (hw : w < W) (f : ℝ → ℝ) {y : ℝ} (hy : y ≤ w) :
    tail w W f y = 0 := by
  rw [tail,smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (sub_pos.mpr hw).le),zero_mul]

theorem tail_full (hw : w < W) (f : ℝ → ℝ) {y : ℝ} (hy : W ≤ y) :
    tail w W f y = f y := by
  rw [tail,smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr hw)).mpr (sub_le_sub_right hy w)),one_mul]

theorem tail_mono (hw : w < W) (hm : Monotone f) (hn : 0 ≤ f w) : Monotone (tail w W f) := by
  intro x y h
  rcases le_or_gt y w with hy|hy
  · rw [tail_zero hw f (h.trans hy),tail_zero hw f hy]
  rcases le_or_gt x w with hx|hx
  · rw [tail_zero hw f hx]
    exact mul_nonneg (smoothTransition.nonneg _) (hn.trans (hm hy.le))
  exact mul_le_mul (transition_mono (div_le_div_of_nonneg_right (sub_le_sub_right h w)
    (sub_pos.mpr hw).le)) (hm h) (hn.trans (hm hx.le)) (smoothTransition.nonneg _)

theorem tail_smooth (w W : ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (tail w W f) :=
  (smoothTransition.contDiff.comp
    ((contDiff_id.sub (contDiff_const (c := w))).div_const (W-w))).mul hf

/-- The energy coordinate is unchanged outside (L,H). -/
structure Warp (L H x z : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  increasing : StrictMono f
  positive : ∀ y, 0 < deriv f y
  lower : ∀ y, y ≤ L → f y = y
  upper : ∀ y, H ≤ y → f y = y
  sends : f x = z

theorem affine_warp {L H l h x z d : ℝ}
    (hL : L < l) (hH : h < H) (hl : l < x) (hh : x < h)
    (hd : 0 < d) (hd' : d ≤ 1)
    (h₁ : d * (x-l) ≤ z-l) (h₂ : d * (h-x) ≤ h-z) :
    ∃ f, Warp L H x z f := by
  let A := fun y : ℝ => z + d * (y-x)
  let R := fun y : ℝ => y - A y
  let S := fun y : ℝ => -R (-y)
  let B := fun y : ℝ => tail h H R y - tail (-l) (-L) S (-y)
  have ma : StrictMono A := fun _ _ hy => add_lt_add_left
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hy x) hd) _
  have mr : Monotone R := by
    intro y t hy
    unfold R A
    linarith only [mul_le_mul_of_nonneg_right hd' (sub_nonneg.mpr hy)]
  have ms : Monotone S := fun _ _ hy => neg_le_neg (mr (neg_le_neg hy))
  have hr : 0 ≤ R h := by unfold R A; linarith only [h₂]
  have hs : 0 ≤ S (-l) := by unfold S R A; linarith only [h₁]
  have mb : Monotone B := fun _ _ hy => sub_le_sub (tail_mono hH mr hr hy)
    (tail_mono (neg_lt_neg hL) ms hs (neg_le_neg hy))
  have ca : ContDiff ℝ ∞ A :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have cr : ContDiff ℝ ∞ R := contDiff_id.sub ca
  have cs : ContDiff ℝ ∞ S := (cr.comp contDiff_id.neg).neg
  have cb : ContDiff ℝ ∞ B :=
    (tail_smooth h H cr).sub ((tail_smooth (-l) (-L) cs).comp contDiff_id.neg)
  refine ⟨fun y => A y + B y,ca.add cb,fun _ _ hy => add_lt_add_of_lt_of_le (ma hy) (mb hy.le),
    fun y => ?_,fun y hy => ?_,fun y hy => ?_,?_⟩
  · have da := ((((hasDerivAt_id' y).sub_const x).const_mul d).const_add z)
    have db := (cb.differentiable (by simp) y).hasDerivAt
    rw [(da.add db).deriv,mul_one]
    exact add_pos_of_pos_of_nonneg hd (slope_sign mb db)
  · have hyh : y ≤ h := hy.trans (hL.trans (hl.trans hh)).le
    unfold B
    rw [tail_zero hH R hyh,
      tail_full (neg_lt_neg hL) S (neg_le_neg hy)]
    unfold S R
    ring
  · have hyl : l ≤ y := ((hl.trans hh).trans hH).le.trans hy
    unfold B
    rw [tail_full hH R hy,
      tail_zero (neg_lt_neg hL) S (neg_le_neg hyl)]
    unfold R
    ring
  unfold B
  rw [tail_zero hH R hh.le,tail_zero (neg_lt_neg hL) S (neg_le_neg hl.le)]
  simp [A]

theorem warp_exists {L H x z : ℝ} (hlx : L < x) (hlz : L < z)
    (hhx : x < H) (hhz : z < H) : ∃ f, Warp L H x z f := by
  obtain ⟨l,hL,hl⟩ := exists_between (lt_min hlx hlz)
  obtain ⟨h,hh,hH⟩ := exists_between (max_lt hhx hhz)
  obtain ⟨hlx',hlz'⟩ := lt_min_iff.mp hl
  obtain ⟨hhx',hhz'⟩ := max_lt_iff.mp hh
  have hp := sub_pos.mpr hlx'
  have hq := sub_pos.mpr hhx'
  let d := min (min 1 ((z-l)/(x-l))) ((h-z)/(h-x))
  have hd : 0 < d := lt_min (lt_min zero_lt_one (div_pos (sub_pos.mpr hlz') hp))
    (div_pos (sub_pos.mpr hhz') hq)
  exact affine_warp hL hH hlx' hhx' hd ((min_le_left _ _).trans (min_le_left _ _))
    ((le_div_iff₀ hp).mp ((min_le_left _ _).trans (min_le_right _ _)))
    ((le_div_iff₀ hq).mp (min_le_right _ _))

end Kasumi.Impact.Interface.Germ
#print axioms Kasumi.Impact.Interface.Germ.glue_mono
#print axioms Kasumi.Impact.Interface.Germ.transition_mono
#print axioms Kasumi.Impact.Interface.Germ.slope_sign
#print axioms Kasumi.Impact.Interface.Germ.tail_zero
#print axioms Kasumi.Impact.Interface.Germ.tail_full
#print axioms Kasumi.Impact.Interface.Germ.tail_mono
#print axioms Kasumi.Impact.Interface.Germ.tail_smooth
#print axioms Kasumi.Impact.Interface.Germ.affine_warp
#print axioms Kasumi.Impact.Interface.Germ.warp_exists
