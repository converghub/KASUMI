import MedianHeatMultiplicity

/-! Two polynomial remainders yield a rational candidate for the interior stationary zero. Its denominator is positive whenever that zero exists. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
def rem2 {K : Type} [_root_.Field K] (a b c : K) := 8*a*c-3*b^2
def rem1 {K : Type} [_root_.Field K] (a b c d : K) := 12*a*d-2*b*c
def rem0 {K : Type} [_root_.Field K] (a b d e : K) := 16*a*e-b*d
def elim1 {K : Type} [_root_.Field K] (a b c d e : K) :=
  2*c*(rem2 a b c)^2-4*a*rem2 a b c*rem0 a b d e-
    3*b*rem2 a b c*rem1 a b c d+4*a*(rem1 a b c d)^2
def elim0 {K : Type} [_root_.Field K] (a b c d e : K) :=
  d*(rem2 a b c)^2-3*b*rem2 a b c*rem0 a b d e+4*a*rem1 a b c d*rem0 a b d e
def candidate {K : Type} [_root_.Field K] (a b c d e : K) :=
  -elim0 a b c d e/elim1 a b c d e

theorem elim_line (h₁ : quartic a b c d e r=0) (h₂ : slope4 a b c d r=0) :
    elim1 a b c d e*r+elim0 a b c d e=0 := by
  obtain ⟨hd,he⟩ := bottom_pair h₁ h₂
  rw [hd,he]
  unfold elim1 elim0 rem2 rem1 rem0
  ring

theorem elim_factor (h₁ : quartic a b c d e r=0) (h₂ : slope4 a b c d r=0) :
    elim1 a b c d e=32*a*(shifted2 a b c r)^2*(4*a*shifted2 a b c r-(shifted3 a b r)^2) := by
  obtain ⟨hd,he⟩ := bottom_pair h₁ h₂
  rw [hd,he]
  unfold elim1 rem2 rem1 rem0 shifted2 shifted3
  ring

theorem repeated (ha : a<0) (h₀ : 0<quartic a b c d e 0)
    (h₃ : 0<quartic a b c d e 1) (hr : r∈Ioo (0:ℝ) 1)
    (h₁ : quartic a b c d e r=0) (h₂ : slope4 a b c d r=0) :
    candidate a b c d e=r := by
  have hw := centered_pos ha h₀ h₃ hr h₁ h₂
  have hp : 0<elim1 a b c d e := by
    rw [elim_factor h₁ h₂]
    apply mul_pos_of_neg_of_neg
    · exact mul_neg_of_neg_of_pos (by linarith only [ha]) (pow_pos hw 2)
    exact sub_neg.mpr ((mul_neg_of_neg_of_pos (by linarith only [ha]) hw).trans_le
      (sq_nonneg _))
  rw [candidate,div_eq_iff hp.ne']
  linarith only [elim_line h₁ h₂]

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.elim_line
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.elim_factor
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.repeated
