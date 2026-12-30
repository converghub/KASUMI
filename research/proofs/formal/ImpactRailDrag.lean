import ImpactRailFlux

/-! Exchange is nonzero in both streams. It cancels from the total,
but the individual thermal equations have different right hand sides. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Film (sign film_coord)

variable (d : Drive) (a : Fluid) (u J : ℝ) (b i : Bool) (x : X)

open Finset

theorem drag :
    PhaseDrag.heat (velocities (pair d a u J b) x) ((pair d a u J b).resistance x) i =
      a.ρ * drift d (x 0)^2 := by
  cases i <;> simp [PhaseDrag.heat,PhaseDrag.dist2,Fintype.sum_bool,Fin.sum_univ_three,
    velocities,pair,body,axial,shearSpeed,sign] <;> ring

theorem force (j : Axis) :
    resistance (pair d a u J b) x i j =
      if j = 2 then a.ρ * sign i * drift d (x 0) else 0 := by
  fin_cases j <;> cases i <;>
    simp +decide [resistance,PhaseDrag.force,PhaseDrag.lap,Fintype.sum_bool,velocities,
      pair,body,axial,shearSpeed,sign] <;> ring

theorem transfer :
    PhaseDrag.lap ((pair d a u J b).exchange x)
      (fun r => ((pair d a u J b).phase r).θ x) i =
      a.ρ * sign i * d.ξ * drift d (x 0)^2 := by
  have ha := temperature_pos a
  cases i <;> simp [PhaseDrag.lap,Fintype.sum_bool,pair,body,sign,factor,exchange] <;>
    field_simp <;> ring
  simp

theorem power :
    energySource (pair d a u J b) x i +
      (∑ j, resistance (pair d a u J b) x i j * (body d a u J b i).v x j) =
      a.ρ * production d i x := by
  have h := (PhaseDrag.local_power _ _ i).symm.trans (drag d a u J b i x)
  rw [energySource,transfer,production]
  simp only [PhaseAffine.dot] at h
  simp only [mul_comm (resistance _ _ _ _)]
  change -_ / 2 - _ + (∑ j, velocities (pair d a u J b) x i j *
    resistance (pair d a u J b) x i j) = _
  unfold resistance
  linear_combination h

theorem transfer_strict :
    PhaseDrag.lap ((pair d a u J b).exchange x)
      (fun r => ((pair d a u J b).phase r).θ x) i ≠ 0 := by
  rw [transfer]
  have hs : sign i ≠ 0 := by cases i <;> norm_num [sign]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero a.density.ne' hs) d.exchange.ne')
    (pow_ne_zero _ (drift_pos d _).ne')

theorem complementary :
    production d true x + production d false x = 2 * drift d (x 0)^2 := by
  simp [production,sign]
  ring

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.drag
#print axioms Kasumi.Impact.Atlas.Rail.force
#print axioms Kasumi.Impact.Atlas.Rail.transfer
#print axioms Kasumi.Impact.Atlas.Rail.power
#print axioms Kasumi.Impact.Atlas.Rail.transfer_strict
#print axioms Kasumi.Impact.Atlas.Rail.complementary
