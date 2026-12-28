import LargeLowerCharge
import Grid

/-! Convolution on a finite torus. A common set of signs can be
transported by several different normalized kernels. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset

open Band Real
variable {h w p : ℕ} [NeZero h] [NeZero w]
  {R T z d : ℝ}

abbrev Label (h w : ℕ) := Cell h w

def drift (h w p : ℕ) := (2*(p:ℝ)-h*w)/(h*w:ℝ)

structure Wave (h w : ℕ) (R d : ℝ) where
  weight : Label h w → ℝ
  t : ℝ
  ok : Bound weight t R d

structure Kernel (h w : ℕ) [NeZero h] [NeZero w] (R T d : ℝ) where
  H : Wave h w R d
  V : Wave h w T d
  oddH : ∀ y x, H.weight (y,1-x) = -H.weight (y,x)
  oddV : ∀ y x, V.weight (1-y,x) = -V.weight (y,x)
  div : ∀ y x, H.weight (y,x+1)-H.weight (y,x) + (V.weight (y+1,x)-V.weight (y,x)) =
    (if (y,x) = 0 then 1 else 0) - 1/(h*w:ℝ)

def Wave.atEdge (G : Wave h w R d) (A : Finset (Label h w)) (j : Label h w) :=
  signal (fun i => G.weight (j-i)) A

def Wave.invoice (G : Wave h w R d) (A : Finset (Label h w)) :=
  ∑ j : Label h w, charge (fun i => G.weight (j-i)) G.t R A

omit [NeZero h] [NeZero w] in
theorem Wave.positive (G : Wave h w R d) (A : Finset (Label h w)) :
    0 ≤ G.invoice A := sum_nonneg fun _ _ => charge_pos _

omit [NeZero h] [NeZero w] in
theorem Wave.small (G : Wave h w R d) (A : Finset (Label h w)) (ha : G.invoice A < 1)
    (j : Label h w) : |G.atEdge A j| ≤ R := by
  exact charge_bound G.ok.slope A
    (lt_of_le_of_lt (single_le_sum (f:=fun j : Label h w =>
      charge (fun i => G.weight (j-i)) G.t R A)
      (fun _ _ => charge_pos _) (mem_univ j)) ha)

theorem Wave.sum (G : Wave h w R d) (p : ℕ) :
    mass univ p G.invoice ≤
      (Fintype.card (Label h w)).choose p * (h*w*2*((294/1000)*exp (-d))) := by
  have hb := sum_le_sum (s:=univ) fun (j : Label h w) _ =>
    (G.ok.perm (Equiv.subLeft j)).charge_sum p
  unfold mass Wave.invoice
  rw [sum_comm]
  refine hb.trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_mul]
  ring

theorem reflect_sum {n : ℕ} [NeZero n] (f : Fin n → ℝ) (hf : ∀ i, f (1-i) = -f i) :
    ∑ i, f i = 0 := by
  have ht : ∑ i, f (1-i) = ∑ i, f i := Equiv.sum_comp (Equiv.subLeft 1) f
  simp only [hf,sum_neg_distrib] at ht
  linarith only [ht]

theorem Kernel.row (G : Kernel h w R T d) (A : Finset (Label h w)) (y : Fin h) :
    ∑ x : Fin w, G.H.atEdge A (y,x) = 0 := by
  unfold Wave.atEdge signal
  rw [sum_comm]
  apply sum_eq_zero
  rintro ⟨a,b⟩ _
  have hz : ∑ x : Fin w, G.H.weight (y-a,x) = 0 :=
    reflect_sum _ (G.oddH (y-a))
  simp only [Prod.mk_sub_mk,← sum_mul]
  rw [show (∑ x : Fin w, G.H.weight (y-a,x-b)) = 0 from
    (Equiv.sum_comp (Equiv.subRight b) (fun x => G.H.weight (y-a,x))).trans hz,zero_mul]

theorem Kernel.col (G : Kernel h w R T d) (A : Finset (Label h w)) (x : Fin w) :
    ∑ y : Fin h, G.V.atEdge A (y,x) = 0 := by
  unfold Wave.atEdge signal
  rw [sum_comm]
  apply sum_eq_zero
  rintro ⟨a,b⟩ _
  have hz : ∑ y : Fin h, G.V.weight (y,x-b) = 0 :=
    reflect_sum _ (fun y => G.oddV y (x-b))
  simp only [Prod.mk_sub_mk,← sum_mul]
  rw [show (∑ y : Fin h, G.V.weight (y-a,x-b)) = 0 from
    (Equiv.sum_comp (Equiv.subRight a) (fun y => G.V.weight (y,x-b))).trans hz,zero_mul]

theorem Kernel.divergence (G : Kernel h w R T d) (A : Finset (Label h w))
    (y : Fin h) (x : Fin w) :
    G.H.atEdge A (y,x+1)-G.H.atEdge A (y,x) +
    (G.V.atEdge A (y+1,x)-G.V.atEdge A (y,x)) =
      signs A (y,x) - drift h w A.card := by
  have hstep (i : Label h w) :
      G.H.weight ((y,x+1)-i)-G.H.weight ((y,x)-i) +
      (G.V.weight ((y+1,x)-i)-G.V.weight ((y,x)-i)) =
      (if (y,x) = i then 1 else 0) - 1/(h*w:ℝ) := by
    rcases i with ⟨a,b⟩
    have hi : (y-a,x-b) = (0 : Label h w) ↔ (y,x) = (a,b) := by
      rw [← Prod.mk_sub_mk,sub_eq_zero]
    simp only [Prod.mk_sub_mk,add_sub_right_comm x 1 b,add_sub_right_comm y 1 a,G.div,hi]
  have he : ∑ i, signs A i = 2*(A.card:ℝ) - h*w := by
    simpa only [total,univ_inter,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
      using signs_total univ A
  unfold Wave.atEdge signal
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  simp only [← sub_mul,← add_mul,hstep]
  simp only [sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,Fintype.sum_ite_eq,
    ← mul_sum,he,drift]
  ring

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Wave.sum
#print axioms Kasumi.Grid.Large.Kernel.divergence
