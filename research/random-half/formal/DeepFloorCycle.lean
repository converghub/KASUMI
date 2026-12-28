import ExtraLowerPlate
import DeepFloorTail

noncomputable section
namespace Kasumi.Grid.Deep
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window

def coefficient (w n : ℕ) (d : ℕ → ℝ) (i : Fin w) :=
  (w:ℝ)*(∑ k ∈ range n, d k)+(i.val+1:ℝ)*d n

omit [NeZero h] [NeZero w] in
theorem tile_sum (w n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (w*n), f i =
      ∑ k ∈ range n, ∑ i ∈ range w, f (w*k+i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,sum_range_add,sum_range_succ,ih]

omit [NeZero h] in
theorem cyclic (n : ℕ) (d : ℕ → ℝ) (hd : d 0 = 0) (f : Fin w → ℝ) :
    (∑ i ∈ range (w*n), Window.point d w i * f i) = ∑ i, coefficient w n d i*f i := by
  rw [tile_sum,sum_comm]
  have hr : ∑ i : Fin w, coefficient w n d i*f i =
      ∑ i ∈ range w, coefficient w n d (i:Fin w)*f i := by
    simpa only [Fin.cast_val_eq_self] using
      Fin.sum_univ_eq_sum_range (fun i : ℕ => coefficient w n d (i:Fin w)*f i) w
  rw [hr]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have hs : ∑ k ∈ range n, d (k+1) = (∑ k ∈ range n, d k)+d n := by
    rw [← sum_range_succ,sum_range_succ' d n,hd,add_zero]
  have ht (k : ℕ) :
      Window.point d w (w*k+i) * f (w*k+i:ℕ) =
        ((w-(i+1:ℝ))*d k+(i+1:ℝ)*d (k+1))*f i := by
    have he : ((w*k+i:ℕ) : Fin w) = i := by
      ext
      simp [Nat.add_mod]
    rw [he,Window.point,Nat.mul_add_div (NeZero.pos _),Nat.div_eq_of_lt hi',add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hi']
    simp only [start,Nat.cast_add,Nat.cast_one]
  simp_rw [ht]
  rw [← sum_mul,sum_add_distrib,← mul_sum,← mul_sum,hs,coefficient,Fin.val_natCast,
    Nat.mod_eq_of_lt hi']
  ring

end Kasumi.Grid.Deep
#print axioms Kasumi.Grid.Deep.cyclic
