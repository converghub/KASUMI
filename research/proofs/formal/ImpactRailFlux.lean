import ImpactRailShear
import ImpactAtlasSum

/-! All eighteen space-time currents on each side of the wave have
continuously differentiable extensions across all boundaries. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Film (sign film_coord)

variable (d : Drive) (a : Fluid) (u J : ℝ) (b i : Bool) (x : X)

theorem deform_smooth (j l : Axis) :
    ContDiff ℝ 1 (fun z => (body d a u J b i).F z j l) := by
  fin_cases j <;> fin_cases l <;> simp [body,tilt] <;>
    first | exact angle_smooth d | exact contDiff_const

theorem mass_smooth (k : Slot) : ContDiff ℝ 1 (mass (body d a u J b i) k) := by
  cases k using Fin.cases with
  | zero => exact contDiff_const (c := a.ρ * 1)
  | succ j =>
    exact (contDiff_const (c := a.ρ)).mul (velocity_smooth d a u J b i j)

theorem column_smooth (j : Axis) (k : Slot) :
    ContDiff ℝ 1 (Piola.column (body d a u J b i) j k) := by
  cases k using Fin.cases with
  | zero => exact contDiff_const (c := (0 : ℝ))
  | succ l => exact (contDiff_const (c := a.ρ)).mul (deform_smooth d a u J b i l j)

theorem pair_smooth : Flow.smooth_all (pair d a u J b) := by
  intro r q k
  let B := body d a u J b r
  have hv := velocity_smooth d a u J b r
  have hm := mass_smooth d a u J b r k
  have hp (j : Axis) : ContDiff ℝ 1 (momentum B j k) :=
    (hm.mul (hv j)).sub (traction_smooth d a u J b r j k)
  have ht : ContDiff ℝ 1 (thermal B k) := by
    refine (hm.mul (contDiff_const (c := internal a))).add ?_
    fin_cases k
    · exact contDiff_const (c := (0 : ℝ))
    · exact contDiff_const (c := (0 : ℝ))
    · exact (contDiff_const (c := a.ρ)).mul (exported_smooth d b r)
    exact contDiff_const (c := (0 : ℝ))
  cases q with
  | mass => exact hm
  | caloric => exact ht
  | impulse j => exact hp j
  | column j =>
    change ContDiff ℝ 1 (Flow.solidOnly B (Piola.column B j) k)
    unfold Flow.solidOnly
    split
    · exact column_smooth _ _ _ _ _ _ _ _
    exact contDiff_const (c := (0 : ℝ))
  | strain j l =>
    change ContDiff ℝ 1 (Flow.solidOnly B (Piola.evolution B j l) k)
    unfold Flow.solidOnly
    split
    · exact (hm.mul (deform_smooth _ _ _ _ _ _ j l)).sub
        ((column_smooth _ _ _ _ _ _ l k).mul (hv j))
    exact contDiff_const (c := (0 : ℝ))
  | energy =>
    have he : ContDiff ℝ 1 (fun z => B.W (B.F z)) := by
      simp only [B,stored_energy]
      exact contDiff_const.mul ((angle_smooth d).pow 2)
    have hk : ContDiff ℝ 1 (kinetic B) :=
      (ContDiff.sum (s := Finset.univ) fun j _ => (hv j).pow 2).div_const _
    exact (ht.add (hm.mul (he.sub hk))).add
      (ContDiff.sum (s := Finset.univ) fun j _ => (hp j).mul (hv j))

theorem regular : Regular (body d a u J b i) x := by
  have h := pair_smooth d a u J b i
  exact ⟨reinforced_potential _,fun j => (velocity_smooth _ _ _ _ _ _ j).differentiable le_rfl x,
    fun j l => (deform_smooth _ _ _ _ _ _ j l).differentiable le_rfl x,
    fun k => (h .mass k).differentiable le_rfl x,
    fun j k => (h (.impulse j) k).differentiable le_rfl x,
    fun k => (h .caloric k).differentiable le_rfl x,
    fun k => (h .energy k).differentiable le_rfl x⟩

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.deform_smooth
#print axioms Kasumi.Impact.Atlas.Rail.mass_smooth
#print axioms Kasumi.Impact.Atlas.Rail.column_smooth
#print axioms Kasumi.Impact.Atlas.Rail.pair_smooth
#print axioms Kasumi.Impact.Atlas.Rail.regular
