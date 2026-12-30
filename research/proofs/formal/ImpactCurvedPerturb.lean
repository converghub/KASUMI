import ImpactCurvedObserve
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Relative profile perturbations, measured in the uniform norm,
are smooth and vanish at all requested stations. The slope at one of
those stations can still be prescribed with arbitrarily small norm. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine

def changes (S : Finset ℝ) : Submodule ℝ (BoundedContinuousFunction ℝ ℝ) where
  carrier := {u | ContDiff ℝ 2 (fun x => u x) ∧ ∀ x ∈ S, u x = 0}
  zero_mem' := ⟨contDiff_const,fun _ _ => rfl⟩
  add_mem' := by
    intro u v hu hv
    refine ⟨hu.1.add hv.1,fun x hx => ?_⟩
    change u x + v x = 0
    rw [hu.2 _ hx,hv.2 _ hx,add_zero]
  smul_mem' := by
    intro c u hu
    refine ⟨contDiff_const.mul hu.1,fun x hx => ?_⟩
    change c * u x = 0
    rw [hu.2 _ hx,mul_zero]

variable (S : Finset ℝ) (y : ℝ)

theorem change_differentiable (u : changes S) :
    DifferentiableAt ℝ (fun x => u.val x) y :=
  u.property.1.differentiable (by norm_num) y

def slopeAt : changes S →ₗ[ℝ] ℝ where
  toFun u := deriv (fun x => u.val x) y
  map_add' u v := ((change_differentiable S y u).hasDerivAt.add
    (change_differentiable S y v).hasDerivAt).deriv
  map_smul' c u := ((change_differentiable S y u).hasDerivAt.const_mul c).deriv

theorem slope_unit (δ : ℝ) (hd : 0 < δ) :
    ∃ u : changes S, ‖u‖ < δ ∧ slopeAt S y u = 1 := by
  obtain ⟨v,hv,hs,hb⟩ := Crossing.arbitrary_slope S y 1 (δ/2) (half_pos hd)
  let u := fun x => v.u x - 1
  have hc : ContDiff ℝ 2 u := v.smooth.sub contDiff_const
  have he (x : ℝ) : ‖u x‖ ≤ δ/2 := (hb x).le
  let b := BoundedContinuousFunction.ofNormedAddCommGroup u hc.continuous (δ/2) he
  have hm : b ∈ changes S := by
    refine ⟨hc,fun x hx => ?_⟩
    change v.u x - 1 = 0
    rw [hs x (Finset.mem_insert_of_mem hx),sub_self]
  refine ⟨⟨b,hm⟩,?_,?_⟩
  · exact lt_of_le_of_lt (BoundedContinuousFunction.norm_le (f := b) (half_pos hd).le |>.mpr he)
      (half_lt_self hd)
  change deriv u y = 1
  exact (((v.smooth.differentiable (by norm_num) y).hasDerivAt.sub_const 1).deriv).trans hv

theorem norm_change (u : changes S) (x : ℝ) : |u.val x| ≤ ‖u‖ := u.val.norm_coe_le_norm x

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.change_differentiable
#print axioms Kasumi.Impact.Atlas.Curved.slope_unit
#print axioms Kasumi.Impact.Atlas.Curved.norm_change
