import PressureWorkDiscount

/-! A pressure optimum at two different parameters is an optimum on the entire affine path. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g k : Mesh V E) (hs : SameLayout g k) (hw : g.w=k.w)
  {u : Vec E} (p : Vec V) (f : Vec E) {z : Vec V}

variable {b t : ℝ} (hb : b ∈ Domain) (ht : t ∈ Domain)
  (hz : Solves (interpolate g k hb) u z)

omit [Fintype V] in
include hs in
theorem path_equation :
    Solves (interpolate g k ht) u z ↔ (1-t) • residual g u z+t • residual k u z=0 := by
  rw [Solves,←sub_eq_zero,show A (interpolate g k ht) z-B (interpolate g k ht) u=
    -residual (interpolate g k ht) u z by rw [residual,neg_sub],neg_eq_zero]
  have he := path_residual g k ht hs u u z
  rw [fixed_path] at he
  rw [he,convex]

omit [Fintype V] in
include hs hz in
theorem shared_pressure (hn : b ≠ t) (hy : Solves (interpolate g k ht) u z) :
    Solves g u z ∧ Solves k u z := by
  have hg := (path_equation g k hs hb).mp hz
  have hk := (path_equation g k hs ht).mp hy
  have hd : (b-t) • (residual k u z-residual g u z)=0 := by
    calc
      _ = (1-b) • residual g u z+b • residual k u z-
        ((1-t) • residual g u z+t • residual k u z) := by module
      _ = 0 := by rw [hg,hk,sub_zero]
  have hr := sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hn))
  rw [hr,←add_smul,sub_add_cancel,one_smul] at hg
  exact ⟨(sub_eq_zero.mp hg).symm,(sub_eq_zero.mp (hr.trans hg)).symm⟩

omit [Fintype V] in
include hs in
theorem shared_all (hg : Solves g u z) (hk : Solves k u z) :
    Solves (interpolate g k ht) u z := by
  rw [path_equation g k hs ht,show residual g u z=0 from sub_eq_zero.mpr hg.symm,
    show residual k u z=0 from sub_eq_zero.mpr hk.symm]
  simp

include hs hw hz in
theorem contact_iff :
    workAt g k u p f t=workAt g k u p f b+(t-b)*rate g k p z ↔
      Solves (interpolate g k ht) u z := by
  have he := tangent_gap g k hs hw p f hb hz t ht
  rw [←eq_comm,←sub_eq_zero,he,div_eq_zero_iff,or_iff_left (two_ne_zero : (2:ℝ) ≠ 0),energy_swap,kernel]
  exact (solutions _ _ _ _ (solved ..)).symm

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.path_equation
#print axioms Kasumi.PressureWork.shared_pressure
#print axioms Kasumi.PressureWork.shared_all
#print axioms Kasumi.PressureWork.contact_iff
