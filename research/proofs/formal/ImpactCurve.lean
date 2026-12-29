import ImpactLoad

/-! The reflected wave curve as a function of pressure change relative
to the incoming compressed state. The small-pressure side is isentropic. -/
noncomputable section
namespace Kasumi.Impact
open Set

variable (a : Fluid) {x y : ℝ}

namespace Fluid

def expansion := (a.g.γ-1)/(2*a.g.γ)
def rarefy (x : ℝ) := 2*a.c/(a.g.γ-1) * ((1+x/a.P)^a.expansion - 1)
def curve (x : ℝ) := a.load.v (max 0 x) + a.rarefy (min 0 x)

theorem expansion_pos : 0 < a.expansion :=
  div_pos (sub_pos.mpr a.g.exponent) (mul_pos zero_lt_two (zero_lt_one.trans a.g.exponent))

theorem rarefy_zero : a.rarefy 0 = 0 := by simp [rarefy]

theorem rarefy_strict : StrictMonoOn a.rarefy (Ioi (-a.P)) := by
  intro x hx y _ h
  have hp : 0 < 1+x/a.P := by
    rw [add_comm,←neg_lt_iff_pos_add,lt_div_iff₀ a.P_pos,neg_one_mul]
    exact hx
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.rpow_lt_rpow hp.le
    (add_lt_add_left (div_lt_div_of_pos_right h a.P_pos) _) a.expansion_pos) _)
      (div_pos (mul_pos zero_lt_two a.c_pos) (sub_pos.mpr a.g.exponent))

theorem curve_cont : ContinuousOn a.curve (Ioi (-a.P)) := by
  unfold curve
  refine ContinuousOn.add (a.load.cont.comp (f := fun x => max 0 x)
    (by fun_prop) (fun x _ => show (0:ℝ) ≤ max 0 x from le_max_left _ _)) ?_
  intro x hx
  have hp : 0 < 1 + min 0 x/a.P := by
    rw [add_comm,←neg_lt_iff_pos_add,lt_div_iff₀ a.P_pos,neg_one_mul]
    exact lt_min (neg_neg_of_pos a.P_pos) hx
  unfold rarefy
  apply ContinuousAt.continuousWithinAt
  have hm : ContinuousAt (fun y : ℝ => 1 + min 0 y/a.P) x := by fun_prop
  exact continuousAt_const.mul ((hm.rpow continuousAt_const
    (Or.inl hp.ne')).sub continuousAt_const)

theorem curve_compress (h : 0 ≤ x) : a.curve x = a.v x := by
  rw [curve,max_eq_right h,min_eq_left h,rarefy_zero,add_zero,load_v]

theorem curve_expand (h : x ≤ 0) : a.curve x = a.rarefy x := by
  rw [curve,max_eq_left h,min_eq_right h,Load.zero,zero_add]

theorem curve_zero : a.curve 0 = 0 := by rw [curve_expand a le_rfl,rarefy_zero]

theorem v_strict (hx : 0 ≤ x) (h : x < y) : a.v x < a.v y := by
  rw [←a.load_v,←a.load_v]
  exact a.load.strict hx (hx.trans h.le) h

theorem curve_strict : StrictMonoOn a.curve (Ioi (-a.P)) := by
  intro x hx y hy h
  rcases le_total 0 x with hx'|hx'
  · rw [a.curve_compress hx',a.curve_compress (hx'.trans h.le)]
    exact a.v_strict hx' h
  rw [a.curve_expand hx']
  rcases le_or_gt y 0 with hy'|hy'
  · rw [a.curve_expand hy']
    exact a.rarefy_strict hx hy h
  rw [a.curve_compress hy'.le]
  have e := a.rarefy_strict.monotoneOn hx (neg_neg_of_pos a.P_pos) hx'
  rw [a.rarefy_zero] at e
  exact e.trans_lt (a.v_pos hy')

end Fluid

end Kasumi.Impact
#print axioms Kasumi.Impact.Fluid.expansion_pos
#print axioms Kasumi.Impact.Fluid.rarefy_zero
#print axioms Kasumi.Impact.Fluid.rarefy_strict
#print axioms Kasumi.Impact.Fluid.curve_cont
#print axioms Kasumi.Impact.Fluid.curve_compress
#print axioms Kasumi.Impact.Fluid.curve_expand
#print axioms Kasumi.Impact.Fluid.curve_zero
#print axioms Kasumi.Impact.Fluid.v_strict
#print axioms Kasumi.Impact.Fluid.curve_strict
