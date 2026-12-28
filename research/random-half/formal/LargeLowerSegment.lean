import LargeLowerProbe
import LargeLowerTorus
import LargeLowerWindow

/-! A segment sum is another skew-symmetric convolution. Only its two anchored translates need tail bounds. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset

structure Guide where
  length : ℕ → ℕ
  toll : ℕ → ℝ

open Real
variable {h w n : ℕ} [NeZero h] [NeZero w] {R d e : ℝ}
    {H : Wave h w R d} {G : Guide}

def Wave.arc (H : Wave h w R d) (l : ℕ) (i : Label h w) :=
  ∑ j ∈ range l, H.weight (i.1,i.2+j)

omit [NeZero h] in
theorem Wave.arc_skew (ho : ∀ y x, H.weight (y,1-x) = -H.weight (y,x)) (l : ℕ) :
    ∃ σ : Label h w → Label h w, Function.Involutive σ ∧ ∀ i, H.arc l (σ i) = -H.arc l i := by
  refine ⟨fun i => (i.1,2-l-i.2),fun i => by simp,?_⟩
  rintro ⟨y,x⟩
  simp only [arc]
  rw [← sum_range_reflect,← sum_neg_distrib]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one,
    show (2:Fin w)-l-x+(l-1-j) = 1-(x+j) by ring,ho]

omit [NeZero h] in
theorem Wave.arc_at (H : Wave h w R d) (A : Finset (Label h w)) (l : ℕ)
    (y : Fin h) (x : Fin w) :
    signal (fun i => H.arc l ((y,x)-i)) A =
      ∑ j ∈ range l, H.atEdge A (y,x+j) := by
  unfold signal arc
  simp only [sum_mul]
  rw [sum_comm]
  simp only [atEdge,signal,Prod.fst_sub,Prod.snd_sub,Prod.mk_sub_mk,sub_add_eq_add_sub]
  rfl

structure Survey (H : Wave h w R d) (G : Guide) (n : ℕ) (e : ℝ) where
  length : ∀ j < n, G.length j ≤ w
  meter : ∀ j : Fin n, Probe (H.arc (G.length j.val)) (G.toll j.val) e

namespace Survey
variable (S : Survey H G n e) (A : Finset (Label h w))

def checkAt (j : Fin n) (y : Fin h) (x : Fin w) :=
  ((S.meter j).perm (Equiv.subLeft (y,x))).ticket A

def invoice := ∑ j : Fin n, ∑ y : Fin h,
  (S.checkAt A j y 0 + S.checkAt A j y (w-G.length j.val : ℕ))

theorem at_nonneg (j : Fin n) (y : Fin h) (x : Fin w) : 0 ≤ S.checkAt A j y x :=
  Probe.nonneg _ _

theorem nonneg : 0 ≤ S.invoice A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    add_nonneg (at_nonneg ..) (at_nonneg ..)

theorem endpoints (hs : S.invoice A < 1) (j : Fin n) (y : Fin h) :
    |Window.prior (fun x => H.atEdge A (y,x)) (G.length j.val)| ≤ G.toll j.val ∧
    |∑ i ∈ range (G.length j.val), H.atEdge A (y,((w-G.length j.val:ℕ):Fin w)+i)| ≤ G.toll j.val := by
  let z := (w-G.length j.val:ℕ)
  have hh : S.checkAt A j y 0 + S.checkAt A j y z < 1 := by
    apply lt_of_le_of_lt _ hs
    apply le_trans _ (single_le_sum (f:=fun j : Fin n => ∑ y : Fin h,
      (S.checkAt A j y 0 + S.checkAt A j y (w-G.length j.val : ℕ)))
      (fun _ _ => sum_nonneg fun _ _ => add_nonneg (at_nonneg ..) (at_nonneg ..)) (mem_univ j))
    exact single_le_sum (f:=fun y => S.checkAt A j y 0 + S.checkAt A j y z)
      (fun _ _ => add_nonneg (at_nonneg ..) (at_nonneg ..)) (mem_univ y)
  have ht (x : Fin w) (hx : S.checkAt A j y x < 1) :
      |∑ i ∈ range (G.length j.val), H.atEdge A (y,x+i)| ≤ G.toll j.val := by
    rw [← H.arc_at]
    exact ((S.meter j).perm (Equiv.subLeft (y,x))).small A hx
  have h0 := ht 0 (lt_of_le_of_lt (le_add_of_nonneg_right (at_nonneg ..)) hh)
  simp only [zero_add] at h0
  exact ⟨h0,ht z (lt_of_le_of_lt (le_add_of_nonneg_left (at_nonneg ..)) hh)⟩

theorem budget (p : ℕ) :
    mass univ p S.invoice ≤
      (Fintype.card (Label h w)).choose p * (n*h*4*exp (-e)) := by
  have h1 (j : Fin n) (y : Fin h) (x : Fin w) :
      mass univ p (fun A => S.checkAt A j y x) ≤ (Fintype.card (Label h w)).choose p * (2*exp (-e)) :=
    ((S.meter j).perm (Equiv.subLeft (y,x))).budget p
  have h2 := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun y _ =>
    add_le_add (h1 j y 0) (h1 j y (w-G.length j.val:ℕ))
  simp only [invoice,mass]
  rw [sum_comm]
  simp only [mass,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h2
  refine le_trans ?_ (h2.trans_eq (by ring))
  apply sum_le_sum
  intro j _
  rw [sum_comm]
  simp only [sum_add_distrib,le_refl]

end Survey

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Survey.budget
#print axioms Kasumi.Grid.Large.Survey.endpoints
#print axioms Kasumi.Grid.Large.Wave.arc_skew
