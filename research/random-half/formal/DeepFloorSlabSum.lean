import DeepFloorCycle

noncomputable section
namespace Kasumi.Grid.Deep
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band

def weights (a c : ℝ) (i : Tile) := a + c*(i.2.val+1:ℝ)
def offset (a c : ℝ) := -(∑ i, weights a c i)/2
def intercept (D : Design) := 14*64*(∑ j, ∑ k ∈ range 8, D.L.X j k)
def rise (D : Design) := 14*(∑ j, D.L.X j 8)

theorem repeat_x (D : Design) (hD : ∀ j, D.L.X j 0 = 0) (A : Finset Tile)
    (i : Fin 128) :
    (∑ x : Fin 512, D.L.amp x.val * signs A (i,x.val)) =
      ∑ j : Fin 64, weights (intercept D) (rise D) (i,j)/14 * signs A (i,j) := by
  rw [Fin.sum_univ_eq_sum_range (fun x => D.L.amp x * signs A (i,x))]
  simp only [Layout.amp,sum_mul]
  rw [sum_comm]
  have he (j : Bool) := cyclic (w:=64) 8 _ (hD j) (fun x => signs A (i,x))
  change (∑ j : Bool, ∑ x ∈ range (64*8), Window.point (D.L.X j) 64 x *
    signs A (i,x)) = _
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul]
  simp only [weights,intercept,rise,coefficient,Fintype.sum_bool,Nat.cast_ofNat]
  ring

theorem repeat_y (D : Design) (hD : D.L.Y = Rim.Y) (g : Fin 128 → ℝ) :
    (∑ y : Fin (2*512), Window.point D.L.Y 128 y.val * g y.val) = ∑ i, 7*g i := by
  rw [Fin.sum_univ_eq_sum_range (fun y => Window.point D.L.Y 128 y * g y),hD]
  change (∑ y ∈ range (128*8), Window.point Rim.Y 128 y * g y) = _
  rw [cyclic 8 _ rfl g]
  refine sum_congr rfl fun i _ => ?_
  norm_num [coefficient,Rim.Y,sum_range_succ]

theorem target_sum (D : Design) (hX : ∀ j, D.L.X j 0 = 0) (hY : D.L.Y = Rim.Y)
    (A : Finset Tile) :
    total (slab (2*512) (2*512) 512) (D.L.reports A) =
      reading (weights (intercept D) (rise D)) (offset (intercept D) (rise D)) A := by
  rw [Layout.reports,mirror_total (by decide : 0 < 512),Fintype.sum_prod_type]
  simp only [Layout.obs,mul_assoc,← mul_sum]
  rw [repeat_y D hY (fun i => ∑ x : Fin 512, D.L.amp x.val * signs A (i,x.val))]
  simp_rw [repeat_x D hX A]
  let f := weights (intercept D) (rise D)
  have he (i : Fin 128) (j : Fin 64) :
      7*(f (i,j)/14 * signs A (i,j)) =
        (if (i,j) ∈ A then f (i,j) else 0)-f (i,j)/2 := by
    unfold signs
    split <;> ring
  have hs : ∑ i : Tile, (if i ∈ A then f i else 0) = ∑ i ∈ A, f i := by
    simp [← sum_filter,filter_mem_eq_inter]
  unfold reading offset
  change (∑ i : Fin 128, 7*∑ j : Fin 64, f (i,j)/14 * signs A (i,j)) =
    -(∑ i, f i)/2 + ∑ i ∈ A, f i
  rw [← hs,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [mul_sum,he,sum_sub_distrib,← sum_div]
  ring

end Kasumi.Grid.Deep
#print axioms Kasumi.Grid.Deep.target_sum
