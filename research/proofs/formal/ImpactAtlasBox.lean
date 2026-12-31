import ImpactAtlasSlab

/-! A slab may be cut further by any other moving walls. The ordering on overlapping faces changes no total. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Control
open Coupled MeasureTheory Set Filter
open scoped Topology

def box (l r : Vec) (extra : List Wall) :=
  lower 1 (l 0) :: upper 1 (r 0) :: lower 2 (l 1) :: upper 2 (r 1) ::
    lower 3 (l 2) :: upper 3 (r 2) :: extra

theorem box_bounded (a b : ℝ) (l r : Vec) (ws : List Wall) :
    IsCompact (closure (cell (slab a b (box l r ws)))) := by
  have hk : IsCompact (Icc (ins 0 a l) (ins 0 b r)) := isCompact_Icc
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro x hx
  simp only [slab,box,cell,mem_inter_iff,after_eq,before_eq,mem_setOf_eq] at hx
  obtain ⟨a₀,b₀,a₁,b₁,a₂,b₂,a₃,b₃,_⟩ := hx
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => rw [ins_self]; exact a₀.le
    | succ i =>
      have h := ins_other (n := 3) 0 a l i
      rw [Fin.succAbove_zero] at h
      rw [h]
      fin_cases i
      · exact a₁.le
      · exact a₂.le
      · exact a₃.le
  intro i
  cases i using Fin.cases with
  | zero => rw [ins_self]; exact b₀.le
  | succ i =>
    have h := ins_other (n := 3) 0 b r i
    rw [Fin.succAbove_zero] at h
    rw [h]
    fin_cases i
    · exact b₁.le
    · exact b₂.le
    · exact b₃.le

variable {α : Type} {p : Patch α} {C : α → Current}

theorem net_invariant (hc : Smooth p C) {ws ds : List Wall} (he : cell ws = cell ds)
    (hp : IsCompact (closure (cell ws))) :
    net p C ws (fun _ => 1) = net p C ds (fun _ => 1) := by
  have hk : IsCompact (closure (cell ds)) := he ▸ hp
  rw [exact_flux hc hp,exact_flux hc hk]
  simp only [unit,he]

theorem order_independent (hc : Smooth p C) {ws ds : List Wall} (he : cell ws = cell ds)
    {φ : Scalar} (ht : Test φ) :
    net p C ws φ = net p C ds φ := by
  rw [gauss hc ws ht,gauss hc ds ht,he]

end Kasumi.Impact.Atlas.Control
#print axioms Kasumi.Impact.Atlas.Control.box_bounded
#print axioms Kasumi.Impact.Atlas.Control.net_invariant
#print axioms Kasumi.Impact.Atlas.Control.order_independent
