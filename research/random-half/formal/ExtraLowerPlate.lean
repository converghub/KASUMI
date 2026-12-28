import ExtraLowerTicket

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band
namespace Design
variable {D : Design} {d e : ℝ} {p : ℕ}

variable {F δ : ℝ} (K : Fleet D d)
  (S : ∀ j, Survey (K j).H (D.L.guide j) D.L.n e)
  (P : ∀ j, Ticket (K j) D.L.z (D.R j) (D.T j) (D.M j))
  (v : D.Valid)


def charge (A : Finset Tile) := Layout.paid K A S + ∑ j, (P j).loss A

def price := Fintype.card Bool *
    (((128:ℕ):ℝ)*((64:ℕ):ℝ)*4*((294/1000)*exp (-d)) +
      D.L.n*((128:ℕ):ℝ)*4*exp (-e)) + ∑ j, (P j).rate

theorem nonneg (A : Finset Tile) : 0 ≤ charge K S P A :=
  add_nonneg (Layout.paid_nonneg K A S) (sum_nonneg fun _ _ => Ticket.nonneg ..)

theorem expected (p : ℕ) :
    mass univ p (charge K S P) ≤ (Fintype.card Tile).choose p * price (e:=e) K P := by
  have hq := sum_le_sum (s:=univ) fun j _ => (P j).expected p
  unfold mass at hq
  rw [sum_comm,← mul_sum] at hq
  rw [price,mul_add]
  unfold mass charge
  rw [sum_add_distrib]
  exact add_le_add (Layout.paid_sum K S p) hq

include v in
theorem fits (A : Finset Tile) (hz : |drift 128 64 A.card| ≤ D.L.z)
    (ha : charge K S P A < 1) :
    Input (unitGrid (2*512) (2*512)) (D.L.reports A) := by
  have hh : Layout.paid K A S < 1 := lt_of_le_of_lt
    (le_add_of_nonneg_right (sum_nonneg fun j _ => (P j).nonneg A)) ha
  obtain ⟨hb,hs⟩ := Layout.paid_each K A S hh
  have ht (j : Bool) : (P j).loss A < 1 :=
    lt_of_le_of_lt ((single_le_sum (s:=univ) (f:=fun j => (P j).loss A)
      (fun i _ => (P i).nonneg A) (mem_univ j)).trans
      (le_add_of_nonneg_left (Layout.paid_nonneg K A S))) ha
  let J : Controls K A := fun j => Classical.choice ((P j).support A hz
    (Layout.bill_each K A hb j).1 (Layout.bill_each K A hb j).2 (ht j))
  exact eligible K A J v S hb hs hz

include v S in
theorem plate (hδ : price (e:=e) K P ≤ δ) (hz : |drift 128 64 p| ≤ D.L.z)
    (he : D.L.goal p = F) :
    Plate (unitGrid (2*512) (2*512)) (slab (2*512) (2*512) 512) D.L.reports p F δ := by
  refine ⟨charge K S P,(expected K S P p).trans (mul_le_mul_of_nonneg_left hδ
    (Nat.cast_nonneg _)),fun A ha => ⟨nonneg K S P A,fun hp => ?_⟩⟩
  rw [← ha] at hz he
  exact ⟨(goal K A v).trans he,fits K S P v A hz hp⟩

end Design

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Design.expected
#print axioms Kasumi.Grid.Extra.Design.plate
