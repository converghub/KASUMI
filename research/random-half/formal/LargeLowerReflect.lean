import LargeLowerField
import LargeLowerBarrier
import ConeFlux

/-! The two halves share every population label. Reflection reverses the residual and the transverse flux. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset
namespace Layout
open Band Real
variable {J : Type} [Fintype J]
    {m h w p : ℕ} [NeZero h] [NeZero w] {d : ℝ}
    {L : Layout J m h w} (hl : L.Valid)
    (K : ∀ j, Kernel h w (L.R j) (L.T j) d) (A : Finset (Label h w))

variable (L) in
def reports := mirror (m:=m) (fun i => L.obs A i.1.val i.2.val)

theorem reports_local : OneSign L.reports := by
  intro i
  refine ⟨((halfMap i).1.val,(halfMap i).2.val),fun A B he => ?_⟩
  simp only [reports,mirror,obs,signs,he]

def U (y x : ℕ) := H K A y (min x (2*m-x))
def W (y x : ℕ) := if x < m then V K A y x else -V K A y (2*m-1-x)

variable {e : ℝ} (S : ∀ j, Survey (K j).H (L.guide j) L.n e)

include hl

theorem eligible (hb : bill K A < 1) (hs : ∀ j, (S j).invoice A < 1) (hz : |drift h w A.card| ≤ L.z) :
    Input (unitGrid (2*m) (2*m)) (L.reports A) := by
  have hu (y : ℕ) (_ : y < 2*m) : U K A y 0 = 0 ∧ U K A y (2*m) = 0 := by
    simp [U,H0 hl]
  have hv (x : ℕ) (_ : x < 2*m) : W K A 0 x = 0 ∧ W K A (2*m) x = 0 := by
    simp [W,V0 hl,Vend hl K A hb]
  refine ⟨⟨Cone.field (U K A) (W K A),?_,?_⟩,?_⟩
  · rintro (⟨y,x⟩|⟨y,x⟩)
    · exact H_bound hl K A S hb hs hz y.isLt (show min (x.val+1) (2*m-(x.val+1)) ≤ m by omega)
    change |W K A (y.val+1) x.val| ≤ 1
    unfold W
    split
    · exact V_bound hl K A hb hz y.isLt ‹_›
    rw [abs_neg]
    exact V_bound hl K A hb hz y.isLt (by omega)
  · funext i
    rw [Cone.field_div _ _ hu hv]
    simp only [U,W,reports,mirror,halfMap]
    by_cases h : i.2.val < m
    · rw [min_eq_left (show i.2.val+1 ≤ 2*m-(i.2.val+1) by omega),
        min_eq_left (show i.2.val ≤ 2*m-i.2.val by omega),
        min_eq_left (show i.2.val ≤ 2*m-1-i.2.val by omega)]
      simp only [if_pos h,field_step]
    have hi := i.2.isLt
    rw [min_eq_right (show 2*m-(i.2.val+1) ≤ i.2.val+1 by omega),
      min_eq_right (show 2*m-i.2.val ≤ i.2.val by omega),
      min_eq_right (show 2*m-1-i.2.val ≤ i.2.val by omega),
      show 2*m-(i.2.val+1) = 2*m-1-i.2.val by omega,
      show 2*m-i.2.val = 2*m-1-i.2.val+1 by omega]
    simp only [if_neg h,← field_step K A]
    ring
  intro i
  have h := obs_bound hl A (halfMap i).1.isLt (halfMap i).2.isLt
  unfold reports mirror
  split
  · exact h
  rwa [abs_neg]

theorem reports_sum (hm : 0 < m) (hb : bill K A < 1) :
    total (slab (2*m) (2*m) m) (L.reports A) = L.goal A.card := by
  rw [reports,mirror_total hm,Fintype.sum_prod_type]
  simp only [← field_step K A,sum_add_distrib]
  have hr (y : Fin (2*m)) :
      (∑ x : Fin m, (H K A y.val (x.val+1) - H K A y.val x.val)) =
        L.η*drift h w A.card*L.path m := by
    rw [Fin.sum_univ_eq_sum_range (fun x => H K A y.val (x+1) - H K A y.val x),sum_range_sub,
      H0 hl,Hend hl K A hb,sub_zero]
  have hc (x : Fin m) :
      (∑ y : Fin (2*m), (V K A (y.val+1) x.val - V K A y.val x.val)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun y => V K A (y+1) x.val - V K A y x.val),
      sum_range_sub (fun y => V K A y x.val),V0 hl,Vend hl K A hb,sub_zero]
  simp only [hr,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [sum_comm]
  simp only [hc,sum_const_zero,add_zero,goal,Nat.cast_mul,Nat.cast_ofNat]
  ring

include K S in
theorem plate (hm : 0 < m) {F δ : ℝ}
    (hz : |drift h w p| ≤ L.z)
    (ht : L.goal p = F)
    (hδ : Fintype.card J * (h*w*4*((294/1000)*exp (-d)) + L.n*h*4*exp (-e)) ≤ δ) :
    Plate (unitGrid (2*m) (2*m)) (slab (2*m) (2*m) m) L.reports p F δ := by
  refine ⟨fun A => paid K A S,(paid_sum K S p).trans
    (mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _)),fun A ha => ⟨paid_nonneg K A S,fun hp => ?_⟩⟩
  obtain ⟨hb,hs⟩ := paid_each K A S hp
  rw [← ha] at ht hz
  exact ⟨(reports_sum hl K A hm hb).trans ht,eligible hl K A S hb hs hz⟩

end Layout

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Layout.plate
#print axioms Kasumi.Grid.Large.Layout.reports_local
