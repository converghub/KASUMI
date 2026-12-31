import ImpactLensExactWeight

/-! A single geometry for every admissible normalized path and mesh. The exact gain supremum is reached by one step to zero. A rational envelope avoids computing an exponential. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface

variable {T s : ℝ} {N : ℕ}

def deadStop (n : ℕ) : ℝ := if n = 0 then 1 else 0

theorem deadStop_valid (N : ℕ) : Relax.Admissible 1 deadStop N := by
  refine ⟨rfl,fun i _ => ?_⟩
  unfold deadStop
  split <;> norm_num

def worst (T : ℝ) := max 1 ((1/(1+T))^2/dissipated T)

theorem worst_exact (hT : 0 < T) : penalty T 1 (deadStop 1) = worst T := by
  have hi := implicit_cap hT Nat.one_pos
  have hh := (ratio_contract hT Nat.one_pos ((le_abs_self _).trans (hi.trans (le_abs_self _)))
    abs_one.le).2
  have ht : |timeGain T 1| ≤ 1 := (le_add_of_nonneg_right (abs_nonneg _)).trans hh
  have hs : 0 ≤ (1/(1+T))^2/dissipated T := div_nonneg (sq_nonneg _) (dissipated_pos hT).le
  simp only [one_div,inv_pow] at hs
  rw [penalty,←max_assoc,max_eq_left ht,solveGain]
  simp [worst,deadStop,implicitUnit,Relax.be,meshStep,abs_of_nonneg hs]

theorem implicit_bound (hT : 0 < T) (hn : 0 < N) : implicitUnit T N ≤ 1/(1+T) := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hu := one_add_mul_le_pow (show -2 ≤ T/N by
    exact (neg_nonpos.mpr (by norm_num : (0:ℝ) ≤ 2)).trans (div_pos hT hN).le) N
  rw [mul_div_cancel₀ _ hN.ne'] at hu
  exact one_div_le_one_div_of_le (by positivity) hu

theorem worst_bound (hT : 0 < T) (hn : 0 < N) (hs : |s| ≤ 1) :
    penalty T N s ≤ worst T := by
  have hi := implicit_cap hT hn
  have hh := (ratio_contract hT hn ((le_abs_self _).trans (hi.trans (le_abs_self _)))
    abs_one.le).2
  have ht : |timeGain T N| ≤ 1 := (le_add_of_nonneg_right (abs_nonneg _)).trans hh
  refine (penalty_ceiling hT hn hs).trans ?_
  rw [penalty,←max_assoc,max_eq_left ht,worst,solveGain,zero_pow (by decide : 2 ≠ 0),
    sub_zero,abs_div,abs_of_nonneg (sq_nonneg _),abs_of_pos (dissipated_pos hT)]
  have hp : 0 < implicitUnit T N := Relax.be_pos one_pos (div_pos hT (Nat.cast_pos.mpr hn)) N
  exact max_le_max le_rfl (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp.le
    (implicit_bound hT hn) 2) (dissipated_pos hT).le)

theorem rational_envelope (hT : 0 < T) : worst T ≤ max 1 (1/(T*(2+T))) := by
  have hx : Relax.decay 1 0 T ≤ 1/(1+T) := by
    rw [Relax.decay,one_mul,zero_sub,Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by positivity) (by simpa [add_comm] using Real.add_one_le_exp T)
  have hu := pow_le_pow_left₀ (Relax.decay_pos one_pos 0 T).le hx 2
  apply max_le_max le_rfl
  rw [div_le_div_iff₀ (dissipated_pos hT) (by positivity),one_mul,dissipated]
  refine le_trans (b:=1-(1/(1+T))^2) (le_of_eq ?_) (sub_le_sub_left hu _)
  field_simp
  ring

theorem all_contractive (hT : 0 < T) (h : 1 ≤ T*(2+T)) (hn : 0 < N) (hs : |s| ≤ 1) :
    penalty T N s = 1 := by
  apply le_antisymm _ (unit_le _ _ _)
  refine (worst_bound hT hn hs).trans ((rational_envelope hT).trans ?_)
  exact max_le le_rfl ((div_le_one (by positivity)).mpr h)

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.deadStop_valid
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.worst_exact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.implicit_bound
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.worst_bound
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.rational_envelope
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.all_contractive
