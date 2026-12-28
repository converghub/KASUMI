import LargeLowerLayout

/-! The interval checks add two translations per row per anchor. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset
namespace Layout
open Band Real
variable {J : Type} [Fintype J]
    {m h w p : ℕ} [NeZero h] [NeZero w] {d : ℝ}
    {L : Layout J m h w} (hl : L.Valid)
    (K : ∀ j, Kernel h w (L.R j) (L.T j) d) (A : Finset (Label h w))
variable {e : ℝ} (S : ∀ j, Survey (K j).H (L.guide j) L.n e)

def extra := ∑ j, (S j).invoice A

def paid := bill K A + extra K A S

theorem extra_nonneg : 0 ≤ extra K A S :=
  sum_nonneg fun _ _ => Survey.nonneg _ _

theorem paid_nonneg : 0 ≤ paid K A S := add_nonneg (bill_nonneg K A) (extra_nonneg K A S)

theorem paid_each (ha : paid K A S < 1) :
    bill K A < 1 ∧ ∀ j, (S j).invoice A < 1 := by
  have hh := lt_of_le_of_lt (le_add_of_nonneg_right (extra_nonneg K A S)) ha
  have he := lt_of_le_of_lt (le_add_of_nonneg_left (bill_nonneg K A)) ha
  refine ⟨hh,fun j => lt_of_le_of_lt ?_ he⟩
  exact single_le_sum (f:=fun j => (S j).invoice A)
    (fun _ _ => Survey.nonneg _ _) (mem_univ j)

theorem extra_sum (p : ℕ) :
    mass univ p (fun A => extra K A S) ≤ (Fintype.card (Label h w)).choose p *
      (Fintype.card J * (L.n*h*4*exp (-e))) := by
  have hs := sum_le_sum (s:=univ) fun j _ => (S j).budget p
  simp only [extra,mass]
  rw [sum_comm]
  refine hs.trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

theorem paid_sum (p : ℕ) :
    mass univ p (fun A => paid K A S) ≤ (Fintype.card (Label h w)).choose p *
      (Fintype.card J * (h*w*4*((294/1000)*exp (-d)) + L.n*h*4*exp (-e))) := by
  simp only [paid,mass,sum_add_distrib]
  exact (add_le_add (bill_sum K p) (extra_sum K S p)).trans_eq (by ring)

end Layout

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Layout.paid_sum
