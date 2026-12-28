import DeepFloorSlabSum

noncomputable section
namespace Kasumi.Grid.Deep
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]


def averageWeight (a c : ℝ) := a + c*(65/2)

theorem profile_sum (g : ℕ → ℝ) :
    ∑ i : Tile, g i.2.val = 128*∑ j ∈ range 64, g j := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat,
    Fin.sum_univ_eq_sum_range g]

theorem profile_first (n : ℕ) :
    (∑ j ∈ range n, ((j:ℝ)+1)) = n*(n+1:ℝ)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; push_cast; ring

theorem profile_second (n : ℕ) :
    (∑ j ∈ range n, ((j:ℝ)+1-65/2)^2) =
      (n:ℝ)*((n+1:ℝ)*(2*n+1)/6 - 65*(n+1:ℝ)/2 + (65/2)^2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; push_cast; ring

theorem weights_total (a c : ℝ) :
    ∑ i, weights a c i = 8192 * averageWeight a c := by
  unfold weights averageWeight
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,
    profile_sum (fun j => (j:ℝ)+1),profile_first]
  norm_num [Tile,Label,Cell]
  ring

theorem weights_centered (a c : ℝ) :
    ∑ i, (weights a c i-averageWeight a c) = 0 := by
  rw [sum_sub_distrib,weights_total,sum_const,nsmul_eq_mul,card_univ]
  norm_num [Tile,Label,Cell]

theorem weights_square (a c : ℝ) :
    ∑ i, (weights a c i-averageWeight a c)^2 = 2795520*c^2 := by
  have he (i : Tile) : weights a c i-averageWeight a c = c*(i.2.val+1-65/2:ℝ) := by
    unfold weights averageWeight
    ring
  simp_rw [he,mul_pow,← mul_sum]
  rw [profile_sum (fun j => ((j:ℝ)+1-65/2)^2),profile_second]
  norm_num
  ring

theorem weights_cut (a c : ℝ) (hc : 0 ≤ c) (r : ℕ) (hr : r ≤ 64) :
    ∑ i, max 0 (a+c*(r+1:ℝ)-weights a c i) = 64*c*r*(r+1:ℝ) := by
  unfold weights
  rw [profile_sum (fun j => max 0 (a+c*(r+1:ℝ)-(a+c*(j+1:ℝ)))),
    ← sum_range_add_sum_Ico _ hr]
  have he : ∑ j ∈ Ico r 64, max 0 (a+c*(r+1:ℝ)-(a+c*(j+1:ℝ))) = 0 := by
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

end Kasumi.Grid.Deep
#print axioms Kasumi.Grid.Deep.weights_square
#print axioms Kasumi.Grid.Deep.weights_cut
