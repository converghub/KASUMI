import DeepFloorHistogram

noncomputable section
namespace Kasumi.Grid.Deep.Spread
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Tide


theorem coefficients (a c : ℝ) (hc : 0 ≤ c) {k : ℕ} (hk : k ≤ 3740) :
    Robust univ (Tide.weights a c) k (269*c) := by
  intro W hW hw v
  obtain ⟨r,hr,hl,hu⟩ := slot a c v 80
  let g := fun i : Place => (refund r (i.2-turn).val:ℝ)
  have hn : (6500:ℝ) ≤ W.card := by
    have h : (univ : Finset Place).card = 10240 := by norm_num [Place,Label,Cell]
    exact_mod_cast (show 6500 ≤ W.card by omega)
  have hs : ∑ i ∈ W, g i ≤ 128 * 21450 :=
    (sum_le_sum_of_subset_of_nonneg hW (fun _ _ _ => Nat.cast_nonneg _)).trans
      (refund_sum r hr)
  have ht (i : Place) : 625*c^2 ≤ (Tide.weights a c i-v)^2+c^2*g i :=
    spacing hc hl hu _ (i.2-turn).isLt
  have hb := sum_le_sum (s:=W) fun i _ => ht i
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at hb
  simp only [power]
  linarith only [hb,mul_le_mul_of_nonneg_left hs (sq_nonneg c),
    mul_le_mul_of_nonneg_right hn (sq_nonneg c),sq_nonneg c]

end Kasumi.Grid.Deep.Spread
#print axioms Kasumi.Grid.Deep.Spread.coefficients
