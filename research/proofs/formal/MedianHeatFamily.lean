import MedianHeatGain

/-! A concrete broad-band family. Any prescribed factor separates the physical tolerance from every tolerance certified through the earlier cubic requirement. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
open Kasumi.BuriedFV
variable {A : Range} {J : List ℝ} {S T : Train A}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

def broadBand (x : ℝ) (hx : 0<x) : Range :=
  ⟨2,2+40/x,by norm_num,le_add_of_nonneg_right (by positivity)⟩

theorem family_data (hx : 0<x) :
    (broadBand x hx).lo<(broadBand x hx).hi ∧
    ratio (broadBand x hx).lo (broadBand x hx).hi=x/8 ∧
    Schedule (broadBand x hx) [1/128] := by
  refine ⟨lt_add_of_pos_right _ (div_pos (by norm_num) hx),?_,?_⟩
  · dsimp only [ratio,broadBand]
    rw [add_sub_cancel_left,div_div_eq_mul_div]
    ring
  constructor
  · intro u hu
    rw [List.mem_singleton] at hu
    rw [hu]
    norm_num
  norm_num [window,broadBand,speed]

theorem unbounded_gain (K : ℝ) (hk : 0<K) :
    ∃ (A : Range) (x w : ℝ), A.lo<A.hi ∧ x∈Ioo (0:ℝ) 1 ∧ Schedule A [1/128] ∧
      atBudget A (1/128) (rateGoal A 3 (1/128) (inflate A x)) w ∧
      sixMedian D g y₀ α L hL A [1/128] w (rateGoal A 3 (1/128) (inflate A x)) ∧
      ∀ d : ℝ, 0≤d → usesHistory D g y₀ α L hL A d (FiniteWidth.CubicWindow.target x) →
        K*d<w := by
  let x := 1/(8*K+1)
  have hp : 0<8*K+1 := by positivity
  have hx : x∈Ioo (0:ℝ) 1 := ⟨by unfold x;positivity,
    (div_lt_iff₀ hp).mpr (by linarith only [hk])⟩
  have he : K*(8*x^2)≤1 := by
    unfold x
    rw [div_pow,one_pow,←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hk,sq_nonneg K]
  let A := broadBand x hx.1
  obtain ⟨ha,hb,hs⟩ := family_data hx.1
  have ht : (0:ℝ)<1/128 := by norm_num
  obtain ⟨w,hw⟩ := (fractional_width ha ht hx).exists
  refine ⟨A,x,w,ha,hx,hs,hw,?_,?_⟩
  · apply upper D g y₀ α L hL ha hs
    simpa only [List.sum_cons,List.sum_nil,add_zero] using hw.2.le
  intro d hd hm
  have hg := factor_gain ha ht hx hb.le hw hd ((history_exact D g y₀ α L hL ha hd).mp hm)
  apply lt_of_le_of_lt _ hg
  have hx₀ := hx.1
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he hd]

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.family_data
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.unbounded_gain
