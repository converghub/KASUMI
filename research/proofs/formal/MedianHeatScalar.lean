import MedianHeatWitness

/-! An attaining real estimator and the sharp uniform error for a sum of three shifted reciprocals, over all measurable or nonmeasurable rules. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
def error (c d : ℝ) := peak c (reach d)/2

def estimate (c d a e v : ℝ) := put
  {z | ∃ U, Carries d U v ∧ powers U 1=a ∧ powers U 2=e ∧ total c U=z}
  (error c d)

theorem estimate_bound (hc : 0<c) (hu : Carries d U v) :
    |total c U-estimate c d (powers U 1) (powers U 2) v|≤error c d := by
  refine put_bound ⟨U,hu,rfl,rfl,rfl⟩ ?_
  rintro _ ⟨V,hv,h₁,h₂,rfl⟩
  rw [error,show 2*(peak c (reach d)/2)=peak c (reach d) by ring]
  exact diameter hc hv hu h₁ h₂

theorem scalar_exact (hc : 0<c) (hd : 0≤d) :
    (∃ F : ℝ → ℝ → List ℝ → ℝ, ∀ (U V : List ℝ), U.length=3 → Lobe.measured d U V →
      |total c U-F (powers U 1) (powers U 2) V|≤r) ↔ error c d≤r := by
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨h₀,h₁,h₂⟩ := reach_bounds hd
    have hh : reach d∈Icc (0:ℝ) (1/2) := ⟨h₀,h₁⟩
    have hu := root_range hh (split_root hc hh)
    obtain ⟨hx,hy⟩ := common_reports (unit_of_half hh) hu h₂
    have hf := hF _ _ rfl hx
    have hg := hF _ _ rfl hy
    obtain ⟨ha,hb⟩ := witness_powers (reach d) (splitAt c (reach d))
    rw [ha,hb] at hf
    rw [error,peak,←witness_gap]
    linarith only [(abs_le.mp hf).2,(abs_le.mp hg).1]
  exact fun h => ⟨fun a e V => estimate c d a e (middleOf V),
    fun _ _ hl he => (estimate_bound hc (Median.compress hl he)).trans h⟩

theorem scalar_strict (hc : 0<c) (hd : 0≤d) (h : d<r) (hr : r≤1/4) :
    error c d<error c r := by
  have ht : 2*d≤1/2 := by linarith only [h,hr]
  have hu : 2*r≤1/2 := by linarith only [hr]
  rw [error,error,reach,reach,min_eq_left ht,min_eq_left hu]
  exact div_lt_div_of_pos_right (peak_strict hc (by positivity) (by linarith only [h]) hu)
    (by norm_num)

theorem scalar_plateau (hc : 0<c) (h : 1/4≤d) : error c d=span c (1/2) (1/2)/2 := by
  rw [error,reach,min_eq_right (by linarith only [h] : (1:ℝ)/2≤2*d),peak]
  congr 2
  unfold splitAt
  split
  · rename_i ht
    have hv := (Classical.choose_spec (single_root ht.1 ht.2).exists).1
    exact le_antisymm hv.2 hv.1
  rename_i h₀
  exact False.elim (h₀ ⟨hc,by norm_num⟩)

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.estimate_bound
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.scalar_exact
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.scalar_strict
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.scalar_plateau
