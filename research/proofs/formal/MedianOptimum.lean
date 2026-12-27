import MedianList
import MedianWitness

/-! All functions of the raw list and the two exact sums have the same minimax risk as functions given only the noisy median and the two sums. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Median
open Set Optic
variable {l t r d u v w x y z a b c s q h B : ℝ} {m j i : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}

theorem raw_exact (hd : 0≤d) : (∃ F, RawSafe d B F) ↔ radius d≤B :=
  ⟨fun ⟨_,hf⟩ => lower_box hd hf,fun h => ⟨_,upper_list h⟩⟩

theorem median_exact (hd : 0≤d) : (∃ F, MedianSafe d B F) ↔ radius d≤B :=
  ⟨fun ⟨_,hf⟩ => (raw_exact hd).mp ⟨_,using_median hf⟩,fun h => ⟨_,upper_median h⟩⟩

theorem minimax (hd : 0≤d) :
    IsLeast {e : ℝ | ∃ F, RawSafe d e F} (radius d) ∧
    IsLeast {e : ℝ | ∃ F, MedianSafe d e F} (radius d) :=
  ⟨⟨⟨_,raw_rule d⟩,fun _ h => (raw_exact hd).mp h⟩,
   ⟨⟨_,median_rule d⟩,fun _ h => (median_exact hd).mp h⟩⟩

theorem compressed_iff (hd : 0≤d) :
    (∃ F, RawSafe d B F) ↔ ∃ F, MedianSafe d B F := by
  rw [raw_exact hd,median_exact hd]

theorem pair_bound (hU : Carries d U v) (hV : Carries d V v)
    (h₁ : powers U 1=powers V 1) (h₂ : powers U 2=powers V 2) :
    |powers U 3/3-powers V 3/3|≤2*radius d := by
  have hx := given_median hU
  have hy := given_median hV
  rw [h₁,h₂] at hx
  exact (abs_sub_le ..).trans ((add_le_add hx (by rw [abs_sub_comm];exact hy)).trans_eq
    (two_mul _).symm)

theorem all_tolerances (hd : 0≤d) :
    (∃ F, RawSafe d B F) ↔
    if d≤1/4 then d*(1-2*d)/4≤B else 1/32≤B := by
  rw [raw_exact hd]
  split
  · rw [cost_narrow (by assumption)]
  rename_i h
  rw [cost_wide (le_of_not_ge h)]

end Kasumi.Buried.Moment.Higher.Median
#print axioms Kasumi.Buried.Moment.Higher.Median.raw_exact
#print axioms Kasumi.Buried.Moment.Higher.Median.median_exact
#print axioms Kasumi.Buried.Moment.Higher.Median.minimax
#print axioms Kasumi.Buried.Moment.Higher.Median.compressed_iff
#print axioms Kasumi.Buried.Moment.Higher.Median.pair_bound
#print axioms Kasumi.Buried.Moment.Higher.Median.all_tolerances
