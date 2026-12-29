import ImpactCrystalFamily

/-! Exact heat range in the prescribed stability window. For larger
classes of stable constitutive functions this gives an inner interval. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine

def lower (A : Crystal) (d : ℝ) := irreversible A d (window A d)
def upper (A : Crystal) (d : ℝ) := irreversible A d (-window A d)
def center (A : Crystal) (d : ℝ) := (lower A d + upper A d)/2
def radius (A : Crystal) (d : ℝ) := (upper A d - lower A d)/2

theorem exp_difference {x : ℝ} (hx : 0 < x) : 2*x ≤ Real.exp x - Real.exp (-x) := by
  let f (t : ℝ) := Real.exp t - Real.exp (-t)
  let g (t : ℝ) := Real.exp t + Real.exp (-t)
  have hf (t : ℝ) : HasDerivAt f (g t) t := by
    apply ((Real.hasDerivAt_exp t).sub ((hasDerivAt_id' t).neg.exp)).congr_deriv
    unfold g
    ring
  obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope f g hx
    (fun y _ => (hf y).continuousAt.continuousWithinAt) (fun y _ => hf y)
  have hg : 2 ≤ g t := by
    have h := Real.exp_pos t
    unfold g
    apply le_of_mul_le_mul_left _ h
    rw [mul_add,←Real.exp_add t (-t),add_neg_cancel,Real.exp_zero]
    nlinarith only [sq_nonneg (Real.exp t - 1)]
  simp only [he,f,neg_zero,sub_self,sub_zero,le_div_iff₀ hx] at hg
  exact hg

variable (A : Crystal) {ν : Vec} (v : Vec) {d q : ℝ}

theorem interval_bounds (hd : 0 < d) :
    0 < lower A d ∧ lower A d < shockPower A d ∧
    shockPower A d < upper A d ∧ upper A d < totalHeat A d := by
  have hw := window_pos A hd
  have hl : |window A d| ≤ window A d := (abs_of_pos hw).le
  have hr : |-window A d| ≤ window A d := by rwa [abs_neg]
  rw [←baseline]
  refine ⟨irreversible_pos A hd hl,decreasing A d hw,decreasing A d (neg_lt_zero.mpr hw),?_⟩
  exact sub_pos.mp ((mul_pos (by norm_num : (0:ℝ) < 3/4)
    (crystal_heat A hd).1).trans_le (compression_floor A hd hr))

theorem radius_formula (d : ℝ) :
    radius A d = impedance A d * A.T *
      (Real.exp (window A d) - Real.exp (-window A d)) / 2 := by
  rw [radius,upper,lower,irreversible,irreversible,Real.exp_add,Real.exp_add,
    specificEntropy,Real.exp_log (temperature_pos A 0)]
  unfold temperature
  ring

theorem radius_floor (hd : 0 < d) :
    0 < impedance A d * A.T * window A d ∧ impedance A d * A.T * window A d ≤ radius A d := by
  have hw := window_pos A hd
  have ht := mul_pos (impedance_pos A d) A.warm
  rw [radius_formula]
  exact ⟨mul_pos ht hw,by linarith only [mul_le_mul_of_nonneg_left (exp_difference hw) ht.le]⟩

theorem window_range (d q : ℝ) :
    (∃ z, |z| ≤ window A d ∧ irreversible A d z = q) ↔
      lower A d ≤ q ∧ q ≤ upper A d := by
  have hm := decreasing A d
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨hm.antitone (abs_le.mp hz).2,hm.antitone (abs_le.mp hz).1⟩
  rintro ⟨hl,hr⟩
  let θ := temperature A d - q / impedance A d
  have hq : q < impedance A d * temperature A d := by
    refine hr.trans_lt ?_
    unfold upper irreversible
    exact mul_lt_mul_of_pos_left (sub_lt_self _ (Real.exp_pos _)) (impedance_pos A d)
  have ht : 0 < θ := sub_pos.mpr ((div_lt_iff₀ (impedance_pos A d)).mpr (by rwa [mul_comm]))
  let z := Real.log θ - specificEntropy A 0
  have he : irreversible A d z = q := by
    rw [irreversible,show specificEntropy A 0 + z = Real.log θ from add_sub_cancel _ _,
      Real.exp_log ht]
    unfold θ
    rw [sub_sub_cancel,mul_div_cancel₀ q (impedance_pos A d).ne']
  rw [←he] at hl hr
  exact ⟨z,abs_le.mpr ⟨le_of_not_gt (fun h => not_le.mpr (hm h) hr),
    le_of_not_gt (fun h => not_le.mpr (hm h) hl)⟩,he⟩

theorem interval_realization (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1) (q : ℝ) :
    (∃ z, |z| ≤ window A d ∧ Realization A ν v d q (modified A d z)
      (specificEntropy A 0) (specificEntropy A d - z)) ↔
    lower A d ≤ q ∧ q ≤ upper A d := by
  rw [←window_range A d]
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨z,hz,(modified_heat A (ν:=ν) v hd z 0).symm.trans (h.fields 0).2.2.2⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨z,hz,realization A v hn hd hu hz⟩

theorem inner_interval (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1)
    (hq : lower A d ≤ q ∧ q ≤ upper A d) : compatible A ν v d q := by
  obtain ⟨z,_,h⟩ := (interval_realization A v hn hd hu q).mpr hq
  exact ⟨_,_,_,h⟩

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.exp_difference
#print axioms Kasumi.Impact.CrystalStability.interval_bounds
#print axioms Kasumi.Impact.CrystalStability.radius_formula
#print axioms Kasumi.Impact.CrystalStability.radius_floor
#print axioms Kasumi.Impact.CrystalStability.window_range
#print axioms Kasumi.Impact.CrystalStability.interval_realization
#print axioms Kasumi.Impact.CrystalStability.inner_interval
