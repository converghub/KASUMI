import PressureWorkEnergy

/-! Compatibility and exact solvability on every finite graph, including disconnected and unanchored components. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

def compatible : Submodule ℝ (Vec V) where
  carrier := {y | ∀ p, invisible g p → dot V p y=0}
  add_mem' := by
    intro x y hx hy p hp
    rw [map_add,hx p hp,hy p hp,add_zero]
  zero_mem' := fun p _ => map_zero _
  smul_mem' := by
    intro r x hx p hp
    rw [map_smul,hx p hp,smul_zero]

theorem net_mem (u : Vec E) : B g u ∈ compatible g := by
  intro p hp
  rw [green,hp.1,map_zero]
  rfl

theorem action_mem (x : Vec V) : A g x ∈ compatible g := by
  intro p hp
  rw [self_adjoint,(null g p).mpr hp,map_zero]

theorem stable : ∀ v ∈ compatible g, A g v ∈ compatible g :=
  fun v _ => action_mem g v

theorem residual_mem (u : Vec E) (p : Vec V) : residual g u p ∈ compatible g :=
  (compatible g).sub_mem (net_mem g u) (action_mem g p)

theorem strict (v : Vec V) (hv : v ∈ compatible g) (hne : v ≠ 0) : 0 < energy g v := by
  refine (energy_nn g v).lt_of_ne fun h₀ => ?_
  exact (dot_pos v hne).ne' (hv v ((kernel g v).mp h₀.symm))

theorem on_domain : Set.InjOn (A g) (compatible g : Set (Vec V)) := by
  intro x hx y hy he
  by_contra hn
  have hp := strict g (x-y) ((compatible g).sub_mem hx hy) (sub_ne_zero.mpr hn)
  rw [energy,map_sub (A g),he,sub_self,map_zero] at hp
  exact lt_irrefl _ hp

theorem cyclic_domain {r : Vec V} (hr : r ∈ compatible g) :
    FullKrylov.cyclic (A g) r ≤ compatible g :=
  FullKrylov.contained _ _ _ (stable g) hr _

theorem right_size {r : Vec V} (hr : r ∈ compatible g) :
    FullKrylov.grade (A g) r ≤ finrank ℝ (compatible g) :=
  FullKrylov.grade_le _ _ _ (stable g) hr

theorem load_iff (y : Vec V) : y ∈ compatible g ↔ ∃ p, A g p=y := by
  constructor
  · intro hy
    obtain ⟨p,_,hp⟩ := (FullKrylov.correction_iff (A g) y (FullKrylov.grade (A g) y)).mpr
      ⟨le_rfl,fun _ hx _ hz => on_domain g (cyclic_domain g hy hx) (cyclic_domain g hy hz)⟩
    exact ⟨p,hp⟩
  rintro ⟨p,rfl⟩
  exact action_mem g p

theorem range_eq : LinearMap.range (A g) = compatible g := by
  ext
  rw [LinearMap.mem_range,←load_iff]

theorem exists_solution (u : Vec E) : ∃ p, Solves g u p :=
  (load_iff g _).mp (net_mem g u)

omit [Fintype E] in
theorem rank_bound : finrank ℝ (compatible g) ≤ Fintype.card V := by
  simpa only [finrank_pi] using (compatible g).finrank_le

theorem rank_exact : finrank ℝ (compatible g)+finrank ℝ (LinearMap.ker (A g)) =
    Fintype.card V := by
  rw [←range_eq,LinearMap.finrank_range_add_finrank_ker,finrank_pi]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.net_mem
#print axioms Kasumi.PressureWork.action_mem
#print axioms Kasumi.PressureWork.stable
#print axioms Kasumi.PressureWork.residual_mem
#print axioms Kasumi.PressureWork.strict
#print axioms Kasumi.PressureWork.on_domain
#print axioms Kasumi.PressureWork.cyclic_domain
#print axioms Kasumi.PressureWork.right_size
#print axioms Kasumi.PressureWork.load_iff
#print axioms Kasumi.PressureWork.range_eq
#print axioms Kasumi.PressureWork.exists_solution
#print axioms Kasumi.PressureWork.rank_bound
#print axioms Kasumi.PressureWork.rank_exact
