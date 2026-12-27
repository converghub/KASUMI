import PressureWorkRange
import PressureWorkRestrict

/-! CG solves at the cyclic grade. The operator may be singular on the ambient space. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

open ExactCG FullKrylov

variable (K : Submodule ℝ (Vec V)) (dom : K ≤ compatible g)
    (st : ∀ x ∈ K, A g x ∈ K) (b p : Vec V) (n : ℕ)

omit [Fintype E] in
theorem induced_pos (x : K) (hx : x ≠ 0) : 0 < induced K x x :=
  dot_pos (x : Vec V) (fun hh => hx (Subtype.ext hh))

omit [Fintype E] in
theorem induced_symm (x y : K) : induced K x y = induced K y x :=
  dot_comm (x : Vec V) (y : Vec V)

theorem induce_A (x y : K) :
    induced K x ((A g).restrict st y) = induced K y ((A g).restrict st x) :=
  self_adjoint g x y

include dom st
theorem induce_pos (x : K) (hx : x ≠ 0) :
    0 < induced K x ((A g).restrict st x) :=
  strict g x (dom x.property) (fun hh => hx (Subtype.ext hh))

theorem cg_sub (h : b-A g p ∈ K) (hn : finrank ℝ K ≤ n) :
    A g (solve (dot V) (A g) b p n) = b := by
  have hh := ExactCG.exact (induced K) ((A g).restrict st) (⟨b-A g p,h⟩ : K) 0 ⊤ (induced_symm K)
    (induced_pos K) (induce_A g K st) (induce_pos g K dom st)
    (fun _ _ => Submodule.mem_top) Submodule.mem_top n (by rw [finrank_top]; exact hn)
  rw [lift_solve _ _ st p b h,map_add]
  have he := congrArg Subtype.val hh
  exact (congrArg (A g p + ·) he).trans (add_sub_cancel _ _)

omit dom st

theorem cg_ends (h : b ∈ compatible g) (hn : grade (A g) (b-A g p) ≤ n) :
    A g (solve (dot V) (A g) b p n) = b := by
  have h' := (compatible g).sub_mem h (action_mem g p)
  exact cg_sub g _ (cyclic_domain g h') (closed _ _).2 b p n (closed _ _).1 hn

theorem no_breakdown (h : b ∈ compatible g) :
    let z := run (dot V) (A g) b p n
    z.r ≠ 0 → 0 < energy g z.p ∧ 0 < dot V z.r z.r ∧ 0 < alpha (dot V) (A g) z := by
  have h' := (compatible g).sub_mem h (action_mem g p)
  let D := compatible g
  let T := (A g).restrict (stable g)
  let r : D := ⟨b-A g p,h'⟩
  have hs : Setup (induced D) T ⊤ :=
    ⟨induced_symm D,induced_pos D,induce_A g D (stable g),
      induce_pos g D le_rfl (stable g),fun _ _ => Submodule.mem_top⟩
  have hd := denominators (x:=0) (b:=r) hs Submodule.mem_top n
  rw [lift_run _ D (stable g) _ _ h']
  intro _ hr
  exact hd (fun hz => hr ((lift_zero D p _).mpr hz))

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.induced_pos
#print axioms Kasumi.PressureWork.induced_symm
#print axioms Kasumi.PressureWork.induce_A
#print axioms Kasumi.PressureWork.induce_pos
#print axioms Kasumi.PressureWork.cg_sub
#print axioms Kasumi.PressureWork.cg_ends
#print axioms Kasumi.PressureWork.no_breakdown
