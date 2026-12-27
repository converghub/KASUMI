import PressureWorkRestrict

noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

open ExactCG FullKrylov
variable {I : Type*} [Fintype I] (T : Vec I →ₗ[ℝ] Vec I) (b x : Vec I)

omit [Fintype I] in
theorem step_in {r v : Vec I} {n : ℕ} (hv : v ∈ space T r n) :
    T v ∈ space T r (n+1) := by
  rw [space]
  exact Submodule.mem_sup_right (Submodule.mem_map_of_mem hv)

theorem cg_in (n : ℕ) :
    let z := run (dot I) T b x n
    z.x-x ∈ space T (b-T x) n ∧ z.r ∈ space T (b-T x) (n+1) ∧
      z.p ∈ space T (b-T x) (n+1) := by
  induction n with
  | zero =>
    have h : b-T x ∈ space T (b-T x) 1 := by
      rw [space]
      exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
    exact ⟨by simp [run],h,h⟩
  | succ n ih =>
    let z := run (dot I) T b x n
    let D := space T (b-T x) (n+1)
    let F := space T (b-T x) (n+1+1)
    obtain ⟨hx,hr,hp⟩ := ih
    have hu : z.x-x ∈ D := growing _ _ _ hx
    have hv : z.r ∈ F := growing _ _ _ hr
    have hw : z.p ∈ F := growing _ _ _ hp
    have ht : ExactCG.residual (dot I) T z ∈ F :=
      F.sub_mem hv (F.smul_mem _ (step_in T hp))
    rw [run,step]
    split_ifs
    · exact ⟨hu,hv,hw⟩
    have h₁ : z.x + alpha (dot I) T z • z.p - x ∈ D := by
      rw [add_sub_right_comm]
      exact D.add_mem hu (D.smul_mem _ hp)
    exact ⟨h₁,ht,F.add_mem ht (F.smul_mem _ hw)⟩

theorem cg_needs (n : ℕ) (he : T (solve (dot I) T b x n) = b) :
    grade T (b-T x) ≤ n := by
  apply ((reach_iff T b x n).mp ?_).1
  exact ⟨_,(cg_in T b x n).1,by rw [add_sub_cancel]; exact he⟩

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.step_in
#print axioms Kasumi.PressureWork.cg_in
#print axioms Kasumi.PressureWork.cg_needs
