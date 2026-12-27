import MedianRule
import MedianOrder

/-! The explicit scalar rule needs the exact first two sums and a report of the median. A complete list can be reduced to that report before the rule is called. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Median
open Set Optic
variable {l t r d u v w x y z a b c s q h B : ℝ} {m j i : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}

def RawSafe (d B : ℝ) (F : ℝ → ℝ → List ℝ → ℝ) :=
  ∀ (U V : List ℝ), U.length=3 → Lobe.measured d U V →
    |powers U 3/3-F (powers U 1) (powers U 2) V|≤B

def MedianSafe (d B : ℝ) (F : ℝ → ℝ → ℝ → ℝ) :=
  ∀ U v, Carries d U v → |powers U 3/3-F (powers U 1) (powers U 2) v|≤B

def fromList {K : Type} [_root_.Field K] [LinearOrder K] (a b d : K) (V : List K) :=
  recover a b d (middleOf V)

theorem given_median (h : Carries d U v) :
    |powers U 3/3-recover (powers U 1) (powers U 2) d v|≤radius d := by
  obtain ⟨hl,hu,ht⟩ := h
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp hl
  obtain ⟨l,r,h₀,h₁,h₂,h₃,hh⟩ := sort (hu x (by simp)) (hu y (by simp)) (hu z (by simp))
  have hp := ordered_safe h₀ h₁ h₂ h₃ ht
  have ha : l+middle x y z+r=x+y+z := by simpa using hh 1
  rw [ha,hh 2,hh 3] at hp
  simpa [powers,testSum,add_assoc] using hp

theorem median_rule (d : ℝ) : MedianSafe d (radius d) (fun a b => recover a b d) :=
  fun _ _ h => given_median h

theorem raw_rule (d : ℝ) : RawSafe d (radius d) (fun a b => fromList a b d) :=
  fun _ _ hl h => given_median (compress hl h)

theorem upper_list (he : radius d≤B) : RawSafe d B (fun a b => fromList a b d) :=
  fun _ _ hl h => (given_median (compress hl h)).trans he

theorem upper_median (he : radius d≤B) : MedianSafe d B (fun a b => recover a b d) :=
  fun _ _ h => (given_median h).trans he

theorem using_median {F : ℝ → ℝ → ℝ → ℝ} (hf : MedianSafe d B F) :
    RawSafe d B (fun a b V => F a b (middleOf V)) :=
  fun _ _ hl h => hf _ _ (compress hl h)

end Kasumi.Buried.Moment.Higher.Median
#print axioms Kasumi.Buried.Moment.Higher.Median.given_median
#print axioms Kasumi.Buried.Moment.Higher.Median.median_rule
#print axioms Kasumi.Buried.Moment.Higher.Median.raw_rule
#print axioms Kasumi.Buried.Moment.Higher.Median.upper_list
#print axioms Kasumi.Buried.Moment.Higher.Median.upper_median
#print axioms Kasumi.Buried.Moment.Higher.Median.using_median
