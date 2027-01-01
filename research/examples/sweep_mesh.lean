import sweep_interval
import sweep_heat

/-! A scalar degree of freedom changes all adjacent elements through
the same displacement. The sum of their rank-one energies is exactly
the potential of the updated global mesh. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material.Sweep
open Coupled hiding elastic

structure Mesh (ι κ : Type*) where
  base : κ → Mat
  dir : ι → Vec
  shape : κ → ι → Vec
  k : κ → ℝ
  p : κ → ℝ
  mass : ι → ℝ
  hk : ∀ i, 0 ≤ k i
  hp : ∀ i, 0 < p i
  hm : ∀ a, 0 < mass a

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

def gradient (M : Mesh ι κ) (q : ι → ℝ) (i : κ) :=
  M.base i + ∑ a, q a • dyad (M.dir a) (M.shape i a)

def Valid (M : Mesh ι κ) (q : ι → ℝ) : Prop :=
  ∀ i, 0 < jac (gradient M q i)

variable {M : Mesh ι κ} {q : ι → ℝ}

def patch (hq : Valid M q) (a : ι) (i : κ) : Element where
  F := gradient M q i
  u := M.dir a
  n := M.shape i a
  k := M.k i
  p := M.p i
  hk := M.hk i
  hp := M.hp i
  hj := hq i

def move (q : ι → ℝ) (a : ι) (x : ℝ) := Function.update q a (q a+x)

def potential (M : Mesh ι κ) (q : ι → ℝ) :=
  ∑ i, (quartic (M.k i) (M.p i) (gradient M q i) (root (jac (gradient M q i))) +
    M.p i * jac (gradient M q i))

def motion (M : Mesh ι κ) (v : ι → ℝ) := ∑ a, kinetic (M.mass a) (v a)

theorem one_change {A : Type*} [AddCommGroup A] (f : ι → ℝ → A) (v : ι → ℝ)
    (a : ι) (u : ℝ) :
    (∑ b, f b (Function.update v a u b)) - (∑ b, f b (v b)) = f a u - f a (v a) := by
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single a]
  · rw [Function.update_self]
  · intro b _ h
    rw [Function.update_of_ne h,sub_self]
  · simp

omit [Fintype κ] in
theorem gradient_move (hq : Valid M q) (a : ι) (x : ℝ) (i : κ) :
    gradient M (move q a x) i =
      segment (patch hq a i).F (dyad (patch hq a i).u (patch hq a i).n) x := by
  have h := one_change (fun b r => r • dyad (M.dir b) (M.shape i b)) q a (q a+x)
  rw [add_smul,add_sub_cancel_left] at h
  simp only [gradient,move,segment,patch,← add_assoc]
  rw [sub_eq_iff_eq_add.mp h]
  abel

omit [Fintype κ] in
theorem valid_iff (hq : Valid M q) (a : ι) (x : ℝ) :
    Valid M (move q a x) ↔ Safe (patch hq a) x := by
  simp only [Valid,Safe,J,gradient_move hq]

theorem stored_move (hq : Valid M q) (a : ι) (x : ℝ) :
    potential M (move q a x) = stored (patch hq a) x := by
  unfold potential stored W J
  exact Finset.sum_congr rfl fun i _ => by rw [gradient_move hq]; rfl

omit [DecidableEq ι] in
theorem stored_initial (hq : Valid M q) (a : ι) :
    potential M q = stored (patch hq a) 0 := by
  simp only [stored,W,J,patch,segment,zero_smul,add_zero,potential]

omit [Fintype κ] in
theorem motion_change (M : Mesh ι κ) (v : ι → ℝ) (a : ι) (u : ℝ) :
    motion M (Function.update v a u) - motion M v =
      kinetic (M.mass a) u - kinetic (M.mass a) (v a) :=
  one_change (fun b => kinetic (M.mass b)) v a u

end Kasumi.FreeBoundary.Material.Sweep
end
#print axioms Kasumi.FreeBoundary.Material.Sweep.one_change
#print axioms Kasumi.FreeBoundary.Material.Sweep.gradient_move
#print axioms Kasumi.FreeBoundary.Material.Sweep.valid_iff
#print axioms Kasumi.FreeBoundary.Material.Sweep.stored_move
#print axioms Kasumi.FreeBoundary.Material.Sweep.stored_initial
#print axioms Kasumi.FreeBoundary.Material.Sweep.motion_change
