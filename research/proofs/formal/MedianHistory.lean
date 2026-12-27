import MedianLift
import MedianOptimum

/-! Matching the complete time history cannot reduce the risk for the third normalized mean. The lower pair shares the whole record, including all marginal velocity statistics in the model. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Median
open Set Optic
variable {l t r d u v w x y z a b c s q h B : ℝ} {m j i : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}

variable {A : Range}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

def usesHistory (A : Range) (d B : ℝ) :=
  ∃ F : History A 2 → List ℝ → ℝ, ∀ (S : Train A) V, S.points.length=3 →
    Lobe.measured d (Lobe.units S) V →
    |powers (Lobe.units S) 3/3-F (history D g y₀ α L hL S 2) V|≤B

def readHistory (Z : History A 2) (d v : ℝ) :=
  recover (Lobe.observations Z 1) (Lobe.observations Z 2) d v

theorem history_bound (S : Train A) (he : Carries d (Lobe.units S) v) :
    |powers (Lobe.units S) 3/3-readHistory (history D g y₀ α L hL S 2) d v|≤radius d := by
  rw [readHistory,Lobe.normalized D g y₀ α L hL S (by decide : 1≤2),
    Lobe.normalized D g y₀ α L hL S (by decide : 2≤2)]
  exact given_median he

theorem history_exact (ha : A.lo<A.hi) (hd : 0≤d) :
    usesHistory D g y₀ α L hL A d B ↔ radius d≤B := by
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨h₀,h₁,_⟩ := reach_bounds hd
    let S := embed A (first (reach d)) (first_valid h₀ h₁)
    let T := embed A (second (reach d)) (second_valid h₀ h₁)
    have hu : Lobe.units S=first (reach d) := embedded ha _
    have hv : Lobe.units T=second (reach d) := embedded ha _
    have hz : history D g y₀ α L hL S 2=history D g y₀ α L hL T 2 :=
      same_information D g y₀ α L hL (matched A h₀ h₁) (by decide)
    have h₂ := hF S (common (reach d)) rfl (by rw [hu];exact first_measured hd)
    have h₃ := hF T (common (reach d)) rfl (by rw [hv];exact second_measured hd)
    rw [hu,hz] at h₂
    rw [hv] at h₃
    rw [radius]
    linarith only [(abs_le.mp h₂).1,(abs_le.mp h₃).2,third_gap (reach d)]
  intro h
  refine ⟨fun Z V => readHistory Z d (middleOf V),fun S V hl he => ?_⟩
  have hp : (Lobe.units S).length=3 := by simpa [Lobe.units] using hl
  exact (history_bound D g y₀ α L hL S (compress hp he)).trans h

theorem history_minimax (ha : A.lo<A.hi) (hd : 0≤d) :
    IsLeast {e : ℝ | usesHistory D g y₀ α L hL A d e} (radius d) :=
  ⟨(history_exact D g y₀ α L hL ha hd).mpr le_rfl,
    fun _ h => (history_exact D g y₀ α L hL ha hd).mp h⟩

end Kasumi.Buried.Moment.Higher.Median
#print axioms Kasumi.Buried.Moment.Higher.Median.history_bound
#print axioms Kasumi.Buried.Moment.Higher.Median.history_exact
#print axioms Kasumi.Buried.Moment.Higher.Median.history_minimax
