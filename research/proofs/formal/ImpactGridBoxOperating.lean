import ImpactGridBoxBounds

/-!
The uniform precision theorem covers targets in the measurement exchange format and
includes frozen trials. Spatial layer counts and physical amplitudes are
unrestricted.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

structure Operating (p : ℕ) (T : ℚ) (d : Grid) : Prop where
  bits : 640 ≤ p
  lower : 1/10^14 ≤ T
  upper : T ≤ 100
  count : d.n ≤ 1000000
  sweeps : d.j ≤ 32

theorem scale_mono {k : ℕ} (hk : k ≤ p) : scale k ≤ scale p :=
  Nat.pow_le_pow_right (by decide) hk

variable (r : Operating p T d)
include r

theorem duration_pos : 0 < T := lt_of_lt_of_le (by norm_num) r.lower

theorem step_min : 1/10^20 ≤ step T d := by
  rw [step,le_div_iff₀ (Nat.cast_pos.mpr d.steps)]
  have hn : (d.n:ℚ) ≤ 1000000 := by exact_mod_cast r.count
  linarith only [hn,r.lower]

theorem rate_min : 1/10^25 ≤ minimumRate T d := by
  have hl := step_pos (duration_pos r) d
  have hu := step_max (duration_pos r) r.upper d
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 1+step T d)
    (add_le_add_left hu 1) 2
  rw [minimumRate,le_div_iff₀ (by positivity)]
  linarith only [step_min r,hs]

theorem critical_size : (2*d.n:ℚ) ≤ 2000000 := by
  exact_mod_cast Nat.mul_le_mul_left 2 r.count

theorem iteration_cost :
    (2*d.n:ℚ) * (4/scale p) ≤ 2/10^186 := by
  have hp : scale 640 ≤ scale p := scale_mono r.bits
  have hb := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 4)
    (Nat.cast_pos.mpr (scale_pos 640)) (Nat.cast_le.mpr hp)
  exact (mul_le_mul (critical_size r) hb
    (div_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)).trans (by decide +kernel)

theorem exp_cost : expBudget p ≤ 2/10^163 :=
  (expBudget_compare r.bits (by decide)).trans (by decide +kernel)

theorem exp_relative {q : ℚ} (hq : |q| ≤ 200) :
    width (expAt p q) ≤ 2/10^163 * (expAt p q).lo :=
  (expAt_relative_width hq ((exp_cost r).trans (by decide +kernel))).trans
    (mul_le_mul_of_nonneg_right (exp_cost r) (expAt_pos p hq).le)

theorem release_min : 1/10^15 ≤ (released p T).lo := by
  refine le_trans (b:=2*T/(1+2*T)) ?_ (le_max_left _ _)
  have ht := duration_pos r
  rw [le_div_iff₀ (by positivity)]
  linarith only [r.lower]

theorem minus_arg : |-2*T| ≤ 200 := by
  rw [neg_mul,abs_neg]
  exact exp_arg (duration_pos r) r.upper

omit r in
theorem decay_floor (hp : expBudget p ≤ 1) (ht : 0 < T) (hu : T ≤ 100) : 1/10^89 ≤ (expAt p (-2*T)).lo := by
  have hr : Real.exp (2*(T:ℝ)) ≤ (11/4)^200 :=
    (Real.exp_le_exp.mpr (by exact_mod_cast (abs_le.mp (exp_arg ht hu)).2)).trans
      exp_200_bound
  have ha : (1:ℝ)/(11/4)^200 ≤ (↑(expAt p (-2*T)).hi:ℝ) := by
    refine le_trans ?_ (decay_holds p ht hu).2
    rw [neg_mul, Real.exp_neg, ←one_div (Real.exp _)]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hr
  have hb : (1:ℚ)/(11/4)^200 ≤ (expAt p (-2*T)).hi := by
    apply (Rat.cast_le (K:=ℝ)).mp
    simpa using ha
  have hq : |-2*T| ≤ 200 := by rw [neg_mul,abs_neg]; exact exp_arg ht hu
  have hc := (expAt_relative_width hq hp).trans
    (mul_le_of_le_one_left (expAt_pos p hq).le hp)
  have hd : (2:ℚ)/10^89 ≤ 1/(11/4)^200 := by decide +kernel
  unfold width at hc
  linarith only [hd,hb,hc]

theorem lower_exp : 1/10^89 ≤ (expAt p (-2*T)).lo :=
  decay_floor ((exp_cost r).trans (by decide +kernel)) (duration_pos r) r.upper

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.scale_mono
#print axioms Kasumi.Impact.Port.GridBox.duration_pos
#print axioms Kasumi.Impact.Port.GridBox.step_min
#print axioms Kasumi.Impact.Port.GridBox.rate_min
#print axioms Kasumi.Impact.Port.GridBox.critical_size
#print axioms Kasumi.Impact.Port.GridBox.iteration_cost
#print axioms Kasumi.Impact.Port.GridBox.exp_cost
#print axioms Kasumi.Impact.Port.GridBox.exp_relative
#print axioms Kasumi.Impact.Port.GridBox.release_min
#print axioms Kasumi.Impact.Port.GridBox.minus_arg
#print axioms Kasumi.Impact.Port.GridBox.decay_floor
#print axioms Kasumi.Impact.Port.GridBox.lower_exp
