import GeneralSlideRates

/-! The momentum source equals the other constituent's velocity
relative to this one. Its heat supplements the shear loss. -/
noncomputable section
namespace Kasumi.General.Slide
open Coupled Finset

variable (s : ℝ) (c i : Bool) (x : X)

theorem momentum_rate (j : Axis) (k : Slot) :
    dx k ((field s c i).momentum j k) x =
      (field s c i).mass k x * dx k (fun z => (field s c i).v z j) x := by
  let b := field s c i
  have h := regular s c i x
  have tr : HasDerivAt (fun t => b.traction j k (ray k x t)) 0 0 := by
    cases k using Fin.cases with
    | zero => exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    | succ l => exact hasDerivAt_const (0 : ℝ) (b.stress x j l)
  have d := ((along (h.m k) k).mul (along (h.velocity j) k)).sub tr
  rw [(along (h.p j k) k).unique d, ray_zero, mass_rate, zero_mul, zero_add, sub_zero]

theorem thermal_rate (k : Slot) :
    dx k ((field s c i).thermal k) x =
      (field s c i).mass k x * dx k (field s c i).e x := by
  let b := field s c i
  have h := regular s c i x
  have q : HasDerivAt (fun t => Fin.cases (motive := fun _ => ℝ) (0 : ℝ) (b.q (ray k x t)) k) (0 : ℝ) 0 := by
    exact hasDerivAt_const (0 : ℝ) (Fin.cases (motive := fun _ => ℝ) (0 : ℝ) (b.q x) k)
  have d := ((along (h.m k) k).mul (along ((energy_c1 s c i).differentiable le_rfl x) k)).add q
  rw [(along (h.u k) k).unique d, ray_zero, mass_rate, zero_mul, zero_add, add_zero]

theorem impulse (j : Axis) :
    divergence ((field s c i).momentum j) x = force i x j := by
  simp only [divergence, momentum_rate, velocity_rate]
  by_cases e : j = 1
  · rw [Fin.sum_univ_succ]
    simp +decide [e, Fin.sum_univ_three, force, basis, Pi.single_apply, Bulk.Field.mass, field]
    ring
  · simp [e, force]

theorem thermal :
    (point s c i x).thermalRate = 1 + 2 * (drift x)^2 := by
  change divergence (field s c i).thermal x = _
  simp only [divergence, thermal_rate, energy_rate]
  rw [Fin.sum_univ_succ]
  simp +decide [Fin.sum_univ_three, basis, Pi.single_apply, Bulk.Field.mass, field]
  ring

theorem laws : (point s c i x).Laws := by
  refine Bulk.Point.laws_of_heat (regular s c i x) one_pos (continuity s c i x)
    (impulse s c i x) ?_ ?_ ?_
  · intro a
    change divergence ((field s c i).column a) x = 0
    rw [column_zero]
    simp [divergence, dx]
  · intro j a
    simp [point, field, Bulk.Field.advect, Bulk.Field.dF, stretch, dx]
  · rw [thermal, point_compression, point_viscous]
    cases i <;> simp +decide [point, Bulk.dot, Bulk.Point.velocity, field, force,
      supply, sign, speed, Fin.sum_univ_three] <;> ring

theorem positive (ht : 0 ≤ x 0) (hl : |distance s x| < 2) :
    0 < (field s c i).e x := by
  have hw : drift x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht])
  have hq : (drift x)^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (Real.exp_pos _).le hw 2
  obtain ⟨a,b⟩ := abs_lt.mp hl
  cases c <;> simp [field, offset, sign] <;> linarith only [ht,hq,a,b]

end Kasumi.General.Slide
#print axioms Kasumi.General.Slide.momentum_rate
#print axioms Kasumi.General.Slide.thermal_rate
#print axioms Kasumi.General.Slide.impulse
#print axioms Kasumi.General.Slide.thermal
#print axioms Kasumi.General.Slide.laws
#print axioms Kasumi.General.Slide.positive
