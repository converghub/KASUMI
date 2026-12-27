import MedianHeatPhysical

/-! The optimal reciprocal estimate attains the six-component bound and preserves the exact sum of the six entries. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
open Kasumi.BuriedFV
variable {A : Range} {J : List ℝ} {S T : Train A}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

def sixTerms (A : Range) (J : List ℝ) (a z : ℝ) :=
  assemble A 3 J (shockAt A J.sum a z) (incoming A J.sum a) (changeExact A J.sum)

def rule (A : Range) (J : List ℝ) (d : ℝ) (H : History A 2) (v : ℝ) :=
  sixTerms A J (Lobe.observations H 1)
    (estimate (ratio A.lo A.hi) d (Lobe.observations H 1) (Lobe.observations H 2) v)

theorem closed_sum (A : Range) (J : List ℝ) (a z : ℝ) :
    closeSum (sixTerms A J a z)=3*changeU A Method.predictor J := by
  simp only [closeSum,sixTerms,assemble,iterError,Nat.cast_ofNat]
  ring

theorem same_risk (ha : A.lo<A.hi) (hs : Schedule A J) (hl : S.points.length=3) (z B : ℝ) :
    Within B (exactTerms D α L hL g y₀ S J) (sixTerms A J (powers (Lobe.units S) 1) z) ↔
      amplitude A.lo A.hi J.sum * |total (ratio A.lo A.hi) (Lobe.units S)-z|≤B := by
  rw [exact_direct D α L hL g y₀ S hs,hl,gross_sum ha hl,sixTerms,
    Kasumi.PressureScan.ideal_error,shock_formula D g y₀ α L hL ha hl (allowed_time hs)]
  rw [shockAt,shockAt,add_sub_add_left_eq_sub,←mul_sub,abs_mul,
    abs_of_nonneg (amp_nonneg ha (allowed_time hs).1)]

theorem upper (ha : A.lo<A.hi) (hs : Schedule A J) (hr : risk A.lo A.hi J.sum d≤r) :
    sixMedian D g y₀ α L hL A J d r := by
  refine ⟨rule A J d,fun S v hv => ?_⟩
  have hl : S.points.length=3 := by simpa [Lobe.units] using hv.1
  rw [rule,Lobe.normalized D g y₀ α L hL S (by decide : 1≤2),
    Lobe.normalized D g y₀ α L hL S (by decide : 2≤2),same_risk D g y₀ α L hL ha hs hl]
  exact (mul_le_mul_of_nonneg_left (estimate_bound (ratio_pos ha) hv)
    (amp_nonneg ha (allowed_time hs).1)).trans hr

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.closed_sum
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.same_risk
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.upper
