import DeepFloorHarbor

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band

theorem target_sum (D : Plan)
    (A : Finset Place) :
    total (slab (2*512) (2*512) 512) (D.reports A) =
      reading (weights (intercept D) (rise D)) (offset (intercept D) (rise D)) A := by
  rw [Plan.reports,mirror_total (by decide : 0 < 512),Fintype.sum_prod_type]
  simp only [Plan.obs,mul_assoc,← mul_sum]
  rw [over_y (fun i => ∑ x : Fin 512, D.amp x.val * signs A (i,x.val))]
  simp_rw [over_x D A]
  let f := weights (intercept D) (rise D)
  have he (i : Fin 128) (j : Fin 80) :
      7*(f (i,j)/14 * signs A (i,j)) =
        (if (i,j) ∈ A then f (i,j) else 0)-f (i,j)/2 := by
    unfold signs
    split <;> ring
  have hs : ∑ i : Place, (if i ∈ A then f i else 0) = ∑ i ∈ A, f i := by
    simp [← sum_filter,filter_mem_eq_inter]
  unfold reading offset
  change (∑ i : Fin 128, 7*∑ j : Fin 80, f (i,j)/14 * signs A (i,j)) =
    -(∑ i, f i)/2 + ∑ i ∈ A, f i
  rw [← hs,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [mul_sum,he,sum_sub_distrib,← sum_div]
  ring


end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.target_sum
