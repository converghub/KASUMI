import ImpactLensExactSurvey

/-! When the solver stops below the implicit energy the last error can amplify drag. The same five probes still suffice with a modified width criterion. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface

variable {T s u d R : ℝ} {N : ℕ}

def penalty (T : ℝ) (N : ℕ) (s : ℝ) :=
  max 1 (max |timeGain T N| |solveGain T N s|)

theorem unit_le (T : ℝ) (N : ℕ) (s : ℝ) : 1 ≤ penalty T N s := le_max_left _ _

theorem penalty_pos (T : ℝ) (N : ℕ) (s : ℝ) : 0 < penalty T N s :=
  zero_lt_one.trans_le (unit_le T N s)

theorem unit_penalty (hT : 0 < T) (hn : 0 < N)
    (hs : implicitUnit T N ≤ |s|) (hs' : |s| ≤ 1) : penalty T N s = 1 := by
  have he := (ratio_contract hT hn hs hs').2
  exact max_eq_left (max_le ((le_add_of_nonneg_right (abs_nonneg _)).trans he)
    ((le_add_of_nonneg_left (abs_nonneg _)).trans he))

theorem winner (T : ℝ) (N : ℕ) (s : ℝ) :
    ∃ i k, |k| = penalty T N s ∧ ∀ x, liftHeat T N s x i = k*x 1 := by
  rcases le_total (max |timeGain T N| |solveGain T N s|) 1 with h|h
  · refine ⟨1,1,by rw [abs_one,penalty,max_eq_left h],fun x => ?_⟩
    rw [one_mul]
    rfl
  rw [penalty,max_eq_right h]
  rcases le_total |timeGain T N| |solveGain T N s| with hk|hk
  · exact ⟨7,solveGain T N s,(max_eq_right hk).symm,fun _ => rfl⟩
  exact ⟨6,timeGain T N,(max_eq_left hk).symm,fun _ => rfl⟩

theorem lift_weighted (T : ℝ) (N : ℕ) (s : ℝ) (x y : Channels) {U V : ℝ}
    (hx : ∀ i, |x i-y i| ≤ U) (hy : |x 1-y 1| ≤ V) (i : Fin 8) :
    |liftHeat T N s x i - liftHeat T N s y i| ≤ max U (penalty T N s * V) := by
  have hl (j) := (hx j).trans (le_max_left U (penalty T N s * V))
  have hd (k : ℝ) (hk : |k| ≤ penalty T N s) :
      |k*x 1-k*y 1| ≤ max U (penalty T N s * V) := by
    rw [←mul_sub,abs_mul]
    exact (mul_le_mul hk hy (abs_nonneg _) (penalty_pos T N s).le).trans (le_max_right _ _)
  fin_cases i
  · exact hl 0
  · exact hl 1
  · exact hl 2
  · exact hl 3
  · exact hl 4
  · exact hl 1
  · exact hd (timeGain T N) ((le_max_left _ _).trans (le_max_right _ _))
  exact hd (solveGain T N s) ((le_max_right _ _).trans (le_max_right _ _))

theorem opposite (x y k : ℝ) (hu : 0 ≤ u) (hd : 0 ≤ d)
    (h₁ : |y-k*(x+u*d)| ≤ R) (h₂ : |y-k*(x+(-u)*d)| ≤ R) : |k| * d * u ≤ R := by
  have hh := (abs_sub_le (k*(x+u*d)) y (k*(x+(-u)*d)))
  rw [abs_sub_comm _ y,show k*(x+u*d)-k*(x+(-u)*d) = k*d*u*2 by ring,
    abs_mul,abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hd,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  linarith only [hh,h₁,h₂]

theorem implicit_cap (hT : 0 < T) (hn : 0 < N) : |implicitUnit T N| ≤ 1 := by
  have hh : 0 < meshStep T N := div_pos hT (Nat.cast_pos.mpr hn)
  rw [abs_of_pos (show 0 < implicitUnit T N from Relax.be_pos one_pos hh N)]
  exact div_le_self zero_le_one (one_le_pow₀ (le_add_of_nonneg_right hh.le))

theorem penalty_ceiling (hT : 0 < T) (hn : 0 < N) (hs : |s| ≤ 1) :
    penalty T N s ≤ penalty T N 0 := by
  rcases le_total (implicitUnit T N) |s| with h|h
  · rw [unit_penalty hT hn h hs]
    exact unit_le T N 0
  have hsq := sq_le_sq.mpr (h.trans (le_abs_self _))
  have h₀ : 0 ≤ solveGain T N s := div_nonneg (sub_nonneg.mpr hsq) (dissipated_pos hT).le
  have h₁ : solveGain T N s ≤ solveGain T N 0 := by
    rw [solveGain,solveGain,div_le_div_iff_of_pos_right (dissipated_pos hT)]
    nlinarith
  unfold penalty
  rw [abs_of_nonneg h₀,abs_of_nonneg (h₀.trans h₁)]
  exact max_le_max le_rfl (max_le_max le_rfl h₁)

theorem penalty_bound (hT : 0 < T) (hn : 0 < N) (hs : |s| ≤ 1) :
    penalty T N s ≤ 1/dissipated T := by
  have hi := implicit_cap hT hn
  have hu : 1 ≤ 1/dissipated T := by
    rw [one_le_div (dissipated_pos hT),dissipated]
    exact sub_le_self _ (sq_nonneg _)
  have hh := (ratio_contract hT hn ((le_abs_self _).trans (hi.trans (le_abs_self _)))
    abs_one.le).2
  refine (penalty_ceiling hT hn hs).trans (max_le hu (max_le
    (((le_add_of_nonneg_right (abs_nonneg _)).trans hh).trans hu) ?_))
  rw [solveGain,abs_div,abs_of_pos (dissipated_pos hT),
    div_le_div_iff_of_pos_right (dissipated_pos hT),zero_pow (by decide : 2 ≠ 0),
    sub_zero,abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq.mpr (hi.trans (le_abs_self _))).trans_eq (one_pow _)

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.unit_le
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.penalty_pos
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.unit_penalty
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.winner
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.lift_weighted
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.opposite
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.implicit_cap
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.penalty_ceiling
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.penalty_bound
