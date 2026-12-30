import ImpactDiffuseFrontShearBody

/-!
All eighteen Eulerian flux rows have C¹ extensions up to both sides of the plane. In
particular the inviscid stress uses the full deformation gradient, including the
time-dependent shear.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

theorem velocity_smooth (i : Axis) : ContDiff ℝ 1 (fun z => (body D P j).v z i) := by
  fin_cases i
  · exact contDiff_const (c := velocity D j 0)
  · exact contDiff_const (c := (0:ℝ))
  exact velocityZ_regular D P j

theorem deformation_smooth (i a : Axis) : ContDiff ℝ 1 (fun z => (body D P j).F z i a) := by
  by_cases h : a = 0
  · subst a
    fin_cases i
    · exact contDiff_const (c := stretchX D j)
    · exact contDiff_const (c := (0:ℝ))
    exact tilt_regular D P j
  simp only [body,axial,if_neg h]
  exact contDiff_const

theorem stress_formula (i a : Axis) :
    stress (body D P j) x i a =
      (if i = a then -(D.A/(stretchX D j)^2) else 0) + (stretchX D j)⁻¹*
        ∑ k, D.k*(body D P j).F x i k * (body D P j).F x a k := by
  simp [stress,body,DiffuseFront.body,elastic,elasticLaw]

theorem traction_regular (i : Axis) (k : Slot) : ContDiff ℝ 1 (traction (body D P j) i k) := by
  cases k using Fin.cases with
  | zero => exact contDiff_const (c := (0:ℝ))
  | succ a =>
    change ContDiff ℝ 1 (fun z => stress (body D P j) z i a)
    simp only [stress_formula]
    exact contDiff_const.add (contDiff_const.mul (ContDiff.sum (s := Finset.univ) fun k _ =>
      (contDiff_const.mul (deformation_smooth D P j i k)).mul (deformation_smooth D P j a k)))

theorem mass_regular (k : Slot) : ContDiff ℝ 1 (mass (body D P j) k) := by
  cases k using Fin.cases with
  | zero => exact contDiff_const (c := (stretchX D j)⁻¹ * 1)
  | succ i => exact contDiff_const.mul (velocity_smooth D P j i)

theorem flux_regular : Flow.smooth_all (region D P j) := by
  let b := body D P j
  have hm := mass_regular D P j
  have hv := velocity_smooth D P j
  have hf := deformation_smooth D P j
  have hc (a : Axis) (k : Slot) : ContDiff ℝ 1 (Piola.column b a k) := by
    cases k using Fin.cases with
    | zero => exact contDiff_const (c := (0:ℝ))
    | succ i => exact contDiff_const.mul (hf i a)
  have hp (i : Axis) (k : Slot) : ContDiff ℝ 1 (momentum b i k) :=
    ((hm k).mul (hv i)).sub (traction_regular D P j i k)
  have he : ContDiff ℝ 1 b.e := contDiff_const.add
    (contDiff_const.mul ((regular_temp D j).comp (contDiff_apply ℝ ℝ (2:Slot))))
  have hu (k : Slot) : ContDiff ℝ 1 (thermal b k) :=
    ((hm k).mul he).add (contDiff_const (c := Fin.cases (motive := fun _ => ℝ) 0 (b.q 0) k))
  have hw : ContDiff ℝ 1 (fun z => b.W (b.F z)) := by
    simp only [b,stored_energy]
    exact (contDiff_const.mul ((contDiff_const.add
      ((tilt_regular D P j).pow 2)).add contDiff_const)).div_const _
  have hk : ContDiff ℝ 1 (kinetic b) :=
    (ContDiff.sum (s := Finset.univ) fun i _ => (hv i).pow 2).div_const _
  intro _ q k
  cases q with
  | mass => exact hm k
  | impulse i => exact hp i k
  | column a => exact hc a k
  | strain i a => exact ((hm k).mul (hf i a)).sub ((hc a k).mul (hv i))
  | caloric => exact hu k
  | energy =>
    exact ((hu k).add ((hm k).mul (hw.sub hk))).add
      (ContDiff.sum (s := Finset.univ) fun i _ => (hp i k).mul (hv i))

theorem body_regular : Regular (body D P j) x := by
  have h := flux_regular D P j ()
  exact ⟨(elasticLaw D).potential,fun i => (velocity_smooth D P j i).differentiable le_rfl x,
    fun i a => (deformation_smooth D P j i a).differentiable le_rfl x,
    fun k => (h .mass k).differentiable le_rfl x,
    fun i k => (h (.impulse i) k).differentiable le_rfl x,
    fun k => (h .caloric k).differentiable le_rfl x,
    fun k => (h .energy k).differentiable le_rfl x⟩

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.velocity_smooth
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.deformation_smooth
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.stress_formula
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.traction_regular
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.mass_regular
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.flux_regular
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.body_regular
