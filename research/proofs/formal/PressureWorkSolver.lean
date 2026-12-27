import PressureWorkKrylov
import PressureWorkCG

/-! The first exact full minimal-residual search and the first exact ordinary CG iterate have the same index, even for an unanchored graph and any starting pressure. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

open FullKrylov
variable (u : Vec E) (p : Vec V)

def steps := grade (A g) (residual g u p)
def CG (n : ℕ) := ExactCG.solve (dot V) (A g) (B g u) p n
def trial (n : ℕ) (f : Vec V → ℝ) := Minimizes (A g) (B g u) p n f
def solution := CG g u p (Fintype.card V)

theorem finite : steps g u p ≤ finrank ℝ (compatible g) :=
  right_size g (residual_mem g u p)

theorem cg_iff (n : ℕ) : Solves g u (CG g u p n) ↔ steps g u p ≤ n :=
  ⟨cg_needs _ _ _ n,cg_ends g _ p n (net_mem g u)⟩

theorem full_iff (n : ℕ) (f : Vec V → ℝ) (h₀ : f 0=0) (h₁ : ∀ r, r ≠ 0 → 0 < f r) :
    ((∃ d, trial g u p n f d) ∧ (∀ d, trial g u p n f d → Solves g u (p+d))) ↔
    steps g u p ≤ n := by
  unfold trial Solves
  rw [gmres_iff _ _ _ _ _ h₀ h₁]
  have h := cyclic_domain g (residual_mem g u p)
  exact ⟨fun hh => hh.1,fun hn => ⟨hn,fun _ hx _ hy => on_domain g (h hx) (h hy)⟩⟩

theorem grade_solves : Solves g u (CG g u p (steps g u p)) :=
  (cg_iff g u p _).mpr le_rfl

theorem solved : Solves g u (solution g u p) :=
  (cg_iff g u p _).mpr ((finite g u p).trans (rank_bound g))

theorem unique_velocity {q : Vec V} (hp : Solves g u p) (hq : Solves g u q) :
    corrected g u p = corrected g u q ∧ S g p = S g q := by
  obtain ⟨hv,hw⟩ := (solutions g p q u hq).mp hp
  rw [map_sub,sub_eq_zero] at hv hw
  exact ⟨by rw [corrected,corrected,J,LinearMap.comp_apply,LinearMap.comp_apply,hv],hw⟩

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.finite
#print axioms Kasumi.PressureWork.cg_iff
#print axioms Kasumi.PressureWork.full_iff
#print axioms Kasumi.PressureWork.grade_solves
#print axioms Kasumi.PressureWork.solved
#print axioms Kasumi.PressureWork.unique_velocity
