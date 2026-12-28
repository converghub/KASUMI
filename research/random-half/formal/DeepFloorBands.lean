import DeepFloorHarbor
import DeepFloorRanks

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]

def averageWeight (a c : ℝ) := a + c*(81/2)

theorem profile_sum (g : ℕ → ℝ) :
    ∑ i : Place, g (i.2-turn).val = 128*∑ j ∈ range 80, g j := by
  have ht : (∑ j : Fin 80, g (j-turn).val) = ∑ j : Fin 80, g j.val :=
    Equiv.sum_comp (Equiv.subRight turn) (fun j => g j.val)
  rw [Fintype.sum_prod_type]
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat,ht,
    Fin.sum_univ_eq_sum_range g]

theorem profile_second (n : ℕ) :
    (∑ j ∈ range n, ((j:ℝ)+1-81/2)^2) =
      (n:ℝ)*((n+1:ℝ)*(2*n+1)/6 - 81*(n+1:ℝ)/2 + (81/2)^2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; push_cast; ring

theorem weights_total (a c : ℝ) :
    ∑ i, weights a c i = 10240 * averageWeight a c := by
  unfold weights averageWeight
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,
    profile_sum (fun j => (j:ℝ)+1),profile_first]
  norm_num [Place,Label,Cell]
  ring

theorem weights_cut (a c : ℝ) (hc : 0 ≤ c) (r : ℕ) (hr : r ≤ 80) :
    ∑ i, max 0 (a+c*(r+1:ℝ)-weights a c i) = 64*c*r*(r+1:ℝ) := by
  unfold weights
  rw [profile_sum (fun j => max 0 (a+c*(r+1:ℝ)-(a+c*(j+1:ℝ)))),
    ← sum_range_add_sum_Ico _ hr]
  have he : ∑ j ∈ Ico r 80, max 0 (a+c*(r+1:ℝ)-(a+c*(j+1:ℝ))) = 0 := by
    refine sum_eq_zero fun j hj => max_eq_left ?_
    have h : (r:ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
    linarith only [mul_le_mul_of_nonneg_left h hc]
  rw [he,add_zero]
  have hf (j : ℕ) (hj : j ∈ range r) :
      max 0 (a+c*(r+1:ℝ)-(a+c*(j+1:ℝ))) = c*(r+1:ℝ)-c*(j+1:ℝ) := by
    have h : (j:ℝ) ≤ r := by exact_mod_cast (mem_range.mp hj).le
    rw [max_eq_right (by linarith only [mul_le_mul_of_nonneg_left h hc] :
      0 ≤ a+c*(r+1:ℝ)-(a+c*(j+1:ℝ)))]
    ring
  rw [sum_congr rfl hf,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,← mul_sum,
    profile_first]
  ring


end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.weights_total
#print axioms Kasumi.Grid.Deep.Tide.weights_cut
