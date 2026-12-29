import ImpactRailExport
import ImpactRailMomentum

/-! The total-energy equation for each stream follows from the calculated
thermal, momentum and deformation rates. Neither kinetic work nor the
elastic storage term is omitted. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Film (sign film_coord)

variable (d : Drive) (a : Fluid) (u J : ℝ) (b i : Bool) (x : X)

open Finset

theorem total_balance :
    divergence (total (body d a u J b i)) x = energySource (pair d a u J b) x i := by
  have h := residual (regular d a u J b i x) (resistance (pair d a u J b) x i)
    (energySource (pair d a u J b) x i)
  simp only [heat,zero_work,loss,Coupled.defect,continuity,impulse,kinematics,
    neg_add_cancel,sub_self,contract,mul_zero,zero_mul,sum_const_zero] at h
  linarith only [h,power d a u J b i x]

theorem interior (hx : x ∈ domain d) : Flow.Interior (pair d a u J b) x := by
  refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩,fun r =>
    ⟨regular d a u J b r x,a.density,(mul_pos a.density (visc_pos d b x hx)).le,le_rfl,
      continuity d a u J b r x,impulse d a u J b r x,total_balance d a u J b r x,
      kinematics d a u J b r x⟩⟩,fun r _ l => solenoidal d a u J b r x l⟩
  · intro r j
    simp only [pair,eq_comm (a := r) (b := j)]
  · intro r j
    exact ite_nonneg le_rfl (half_pos a.density).le
  · intro r j
    simp only [pair,eq_comm (a := r) (b := j)]
  intro r j
  exact ite_nonneg le_rfl (exchange_pos d a x).le

theorem invariants (hx : x ∈ domain d) (hy : 0 < x 2) :
    0 < PhaseDrag.heat (velocities (pair d a u J b) x) ((pair d a u J b).resistance x) i ∧
    0 < viscosity (body d a u J b i) x ∧ 0 < (body d a u J b i).q x 1 ∧
    0 < (body d a u J b i).θ x ∧
    PhaseDrag.lap ((pair d a u J b).exchange x)
        (fun j => ((pair d a u J b).phase j).θ x) i ≠ 0 := by
  rw [drag,loss]
  exact ⟨mul_pos a.density (sq_pos_of_pos (drift_pos d _)),
    mul_pos (mul_pos a.density (visc_pos d b x hx)) (sq_pos_of_pos (mul_pos d.shear hy)),
    mul_pos a.density (exported_pos d b i x hx hy),regular_temperature d a u J b i x hx.2.2,
    transfer_strict d a u J b i x⟩

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.total_balance
#print axioms Kasumi.Impact.Atlas.Rail.interior
#print axioms Kasumi.Impact.Atlas.Rail.invariants
