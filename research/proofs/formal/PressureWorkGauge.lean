import PressureWorkSolver
import PressureWorkComponent

noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

theorem unique_iff (u : Vec E) : (∃! p, Solves g u p) ↔ Anchored g := by
  constructor
  · rintro ⟨p,hp,h⟩
    by_contra ha
    obtain ⟨q,hq,hz⟩ := ungrounded g ha
    have he := h (q+p) ((solutions g _ p u hp).mpr (by rw [add_sub_cancel_right]; exact hz))
    exact hq (add_eq_right.mp he)
  intro ha
  obtain ⟨p,hp⟩ := exists_solution g u
  exact ⟨p,hp,fun q hq => (injective_iff g).mpr ha (hq.trans hp.symm)⟩

omit [Fintype E] in
theorem unanchored_rank (ha : ¬Anchored g) :
    finrank ℝ (compatible g) < Fintype.card V := by
  obtain ⟨q,hq,hz⟩ := ungrounded g ha
  have hs : compatible g < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun he => ?_
    have hq' : q ∈ compatible g := he.symm ▸ Submodule.mem_top
    exact (dot_pos q hq).ne' (hq' q hz)
  have hh := Submodule.finrank_lt_finrank_of_lt hs
  rwa [finrank_top,finrank_pi] at hh

theorem no_storage [Nonempty V] (h : ∀ i, g.s i=0) (u : Vec E) (p : Vec V) :
    steps g u p ≤ Fintype.card V-1 := by
  have ha : ¬Anchored g := by
    intro ha
    obtain ⟨i⟩ := ‹Nonempty V›
    obtain ⟨j,_,hj⟩ := ha i
    exact hj.ne' (h j)
  have hh := lt_of_le_of_lt (finite g u p) (unanchored_rank g ha)
  omega

theorem constant_gauge [Nonempty V] (hc : ∀ i j, Linked g i j)
    (h : ∀ i, g.s i=0) (u : Vec E) (p q : Vec V) (hp : Solves g u p) :
    Solves g u q ↔ ∃ c : ℝ, ∀ i, q i=p i+c := by
  rw [solutions g q p u hp]
  constructor
  · rintro ⟨hz,_⟩
    obtain ⟨i⟩ := ‹Nonempty V›
    refine ⟨(q-p) i,fun j => ?_⟩
    rw [locally_constant g hz (hc i j),Pi.sub_apply]; ring
  rintro ⟨c,hc'⟩
  have he : q-p = fun _ => c := funext fun i => by rw [Pi.sub_apply,hc']; ring
  exact ⟨by rw [he,grad_const], by funext i; rw [mem_S,h i,zero_mul]; rfl⟩

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.unique_iff
#print axioms Kasumi.PressureWork.unanchored_rank
#print axioms Kasumi.PressureWork.no_storage
#print axioms Kasumi.PressureWork.constant_gauge
