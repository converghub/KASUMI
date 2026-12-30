import ImpactDiffuseFrontShearExperiment

/-!
The distributional curl has no surface measure. For each antisymmetric pair of velocity
derivatives the jump in the singular part cancels. The only nonzero classical component is the
second one.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

variable (i a : Axis)

def directional (k : Slot) : Scalar :=
  if k = a.succ then fun z => (body D P j).v z i else 0
def rotation (k : Slot) (z : X) :=
  directional D P j i a k z - directional D P j a i k z

theorem directional_regular (k : Slot) : ContDiff ℝ 1 (directional D P j i a k) := by
  rw [directional]
  split
  · exact velocity_smooth D P j i
  exact contDiff_const (c := (0:ℝ))

theorem directional_div :
    divergence (directional D P j i a) x = grad (body D P j) x i a := by
  rw [divergence,Finset.sum_eq_single a.succ]
  · rw [directional,if_pos rfl]
    rfl
  · intro k _ h
    simp [directional,h,dx]
  simp

theorem directional_flux :
    normal (fun b => directional D P b i a) (Curved.shock D.speed) j x =
      (body D P j).v x i * ν a := by
  rw [normal,Wedge.work,Finset.sum_eq_single a.succ]
  · rw [directional,if_pos rfl]
    have he := (Curved.shock_frame D.speed x).spatial a
    rw [one_mul] at he
    exact congrArg (fun z => (body D P j).v x i * z) he
  · intro k _ h
    simp [directional,h]
  simp

theorem rotation_regular (k : Slot) : ContDiff ℝ 1 (rotation D P j i a k) :=
  (directional_regular D P j i a k).sub (directional_regular D P j a i k)

theorem rotation_div : divergence (rotation D P j i a) x =
    grad (body D P j) x i a - grad (body D P j) x a i := by
  rw [← directional_div,← directional_div,divergence,divergence,divergence,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (along ((rotation_regular D P j i a k).differentiable le_rfl x) k).unique
    ((along ((directional_regular D P j i a k).differentiable le_rfl x) k).sub
      (along ((directional_regular D P j a i k).differentiable le_rfl x) k))

theorem rotation_flux :
    normal (fun b => rotation D P b i a) (Curved.shock D.speed) j x =
      (body D P j).v x i * ν a - (body D P j).v x a * ν i := by
  rw [← directional_flux,← directional_flux]
  simp only [normal,Wedge.work,rotation,sub_mul,Finset.sum_sub_distrib]

theorem no_sheet :
    jump (fun b => rotation D P b i a) ∘
      meet (Curved.shock D.speed) (.leaf false) (.leaf true) = 0 := by
  funext y
  have hv := (imprint D P _ (on_face D y)).2
  simp only [Function.comp_def,jump,meet,near,point,rotation_flux,Pi.zero_apply]
  fin_cases i <;> fin_cases a <;> simp +decide [body,motion,ν,hv]

theorem rotation_weak :
    Weak (readout (halves D) (fun b => rotation D P b i a))
      (account (fun b z => grad (body D P b) z i a - grad (body D P b) z a i) 0 (halves D)) := by
  have hr : Smooth (halves D) (fun b => rotation D P b i a) :=
    ⟨rotation_regular D P false i a,rotation_regular D P true i a⟩
  have h := global_weak hr
  have he (b : Bool) : divergence (rotation D P b i a) =
      fun z => grad (body D P b) z i a - grad (body D P b) z a i :=
    funext fun z => rotation_div D P b z i a
  simp only [halves,account,density,he,no_sheet] at h ⊢
  exact h

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.directional_regular
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.directional_div
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.directional_flux
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.rotation_regular
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.rotation_div
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.rotation_flux
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.no_sheet
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.rotation_weak
