import PressureWorkRationalPeak
import PressureWorkFit

/-! A rank-changing endpoint admits an exact pressure whose residual at the opposite endpoint is solvable by the current operator. It minimizes opposite-endpoint energy across gauges. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

variable {V E : Type*} [Fintype V] [Fintype E] (g k : Mesh V E)

def Adapted (u : Vec E) (z : Vec V) :=
  Solves g u z ∧ residual k u z ∈ compatible g

theorem projected (K : Submodule ℝ (Vec V)) (p : Vec V) :
    ∃ h ∈ K, ∀ w ∈ K, dot V w (A k (p-h))=0 := by
  let b := Module.finBasis ℝ K
  let x := fun i => lift k (K.subtype (b i))
  have hu (a : Vec (Fin (finrank ℝ K))) :
      synth x a = lift k (K.subtype (b.equivFun.symm a)) := by
    rw [synthesis]
    have he := b.sum_equivFun (b.equivFun.symm a)
    rw [LinearEquiv.apply_symm_apply] at he
    rw [←he,map_sum,map_sum]
    simp only [x,map_smul]
  let a := fit k x (lift k p)
  let h := b.equivFun.symm a
  refine ⟨K.subtype h,h.property,?_⟩
  intro w hw
  let v : K := ⟨w,hw⟩
  have he := fit_orth k x (lift k p) (b.equivFun v)
  rw [hu,LinearEquiv.symm_apply_apply,hu,←map_sub,dual,compose] at he
  exact he

theorem adapt (hs : SameLayout g k) (u : Vec E) :
    ∃ z, Adapted g k u z := by
  obtain ⟨p,hp⟩ := exists_solution g u
  obtain ⟨h,hh,ho⟩ := projected k (LinearMap.ker (A g)) p
  refine ⟨p-h,?_,?_⟩
  · rw [Solves,map_sub,LinearMap.mem_ker.mp hh,sub_zero]
    exact hp
  intro w hw
  rw [residual,←common_B g k hs,map_sub,ho w (LinearMap.mem_ker.mpr ((null ..).mpr hw)),
    net_mem g u w hw,sub_zero]

theorem least_endpoint {u : Vec E} {z : Vec V} (hs : SameLayout g k)
    (hz : Adapted g k u z) (y : Vec V) (hy : Solves g u y) :
    energy k y=energy k z+energy k (y-z) := by
  have hw := (solutions g y z u hz.1).mp hy
  have he := hz.2 (y-z) hw
  rw [residual,←common_B g k hs,map_sub,net_mem g u _ hw,
    zero_sub,neg_eq_zero,self_adjoint] at he
  have hd := energy_add k z (y-z)
  rw [add_sub_cancel,he,mul_zero,add_zero] at hd
  exact hd

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.projected
#print axioms Kasumi.PressureWork.adapt
#print axioms Kasumi.PressureWork.least_endpoint
