import material_record

noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open Set Filter
open scoped Topology

open MeasureTheory

theorem recorded_threshold :
    ¬ StronglyElliptic Record.stiffness Record.pressure (axial Record.axial Record.lateral 0) ∧
    well Record.axial Record.lateral ^ 2 = Record.well_squared ∧
    ∀ s : ℝ, s^2 = Record.well_squared →
      (fun i => first Record.stiffness Record.pressure (axial Record.axial Record.lateral s) i 2) =
        ![0,0,-(Record.axial*Record.lateral*Record.fluid_pressure)] := by
  obtain ⟨hb,hab,hk,hp,_,_,_,_,_,_,_,ha,hw,hm⟩ := Record.checked_material
  obtain ⟨_,hw',hs⟩ := matched_wells hb ha hk Record.pressure
  refine ⟨fun h => (not_lt_of_ge ha.le) ((elliptic_iff hk hp hb hab).mp h),hw'.trans hw.symm,?_⟩
  intro s he
  rw [hm]
  exact (hs s (he.trans (hw.trans hw'.symm))).1

theorem recorded_fields {w : ℝ → ℝ} (hw : Equilibrium w) :
    ∀ᵐ X : Vec, let z := X 2
      let F := grad w X
      jac F = (if z < 0 then Record.solid_jacobian else Record.fluid_jacobian) ∧
      refDensity z / jac F = (if z < 0 then (128/9)/6 else
        if z < 1 then Record.liquid_density else Record.gas_density) ∧
      1 / (jac F)^2 = (if z < 0 then Record.solid_pressure else Record.fluid_pressure) ∧
      old (rigidity z) 1 F = (if z < 0 then Record.solid_energy else Record.fluid_energy) := by
  filter_upwards [hw.2.2.2] with X hx
  obtain ⟨hj,_,he,_⟩ := hx
  dsimp only
  rw [hj,he]
  by_cases hs : X 2 < 0 <;> by_cases hf : X 2 < 1 <;>
    norm_num [refDensity,hs,hf,Record.solid_jacobian,Record.fluid_jacobian,
      Record.liquid_density,Record.gas_density,Record.solid_pressure,Record.fluid_pressure,
      Record.solid_energy,Record.fluid_energy]

theorem recorded_probe :
    normal 4 = Record.normal_piola ∧ normal (4+Record.probe) = Record.plus ∧
    normal (-4+Record.probe) = Record.minus ∧
    (∀ η : ℝ, 0 ≤ η →
      ((¬ ∃ y, |y-Record.plus| ≤ η ∧ |y-Record.minus| ≤ η) ↔ η < Record.noise_threshold)) ∧
    Record.noise < Record.noise_threshold := by
  have h : normal (4+Record.probe) = Record.plus := by
    norm_num [normal,Record.probe,Record.plus]
  have h' : normal (-4+Record.probe) = Record.minus := by
    norm_num [normal,Record.probe,Record.minus]
  refine ⟨by norm_num [Record.normal_piola,normal],h,h',?_,by norm_num [Record.noise,
    Record.noise_threshold]⟩
  intro η hη
  rw [← h,← h',show Record.noise_threshold = 64*Record.probe/9 by
    norm_num [Record.noise_threshold,Record.probe]]
  exact probe_iff (by norm_num [Record.probe]) hη

theorem recorded_pulse :
    Pulse.speed Record.frequency 1 (-1) = Record.centre_speed ∧
    Pulse.mass Record.frequency ≤ Record.integrated_force_bound ∧
    Record.ratio_lower * Pulse.mass Record.frequency ≤ Record.centre_speed ∧
    1 / jac Pulse.fluidF ^ 2 = Record.pulse_pressure := by
  have hm := (Pulse.integrated (n := Record.frequency) (by norm_num [Record.frequency])).2
  have he : 2048 / Record.frequency ^ 2 = Record.integrated_force_bound := by
    norm_num [Record.frequency,Record.integrated_force_bound]
  refine ⟨?_,hm.trans_eq he,?_,?_⟩
  · rw [Pulse.centre]
    norm_num [Record.frequency,Record.centre_speed]
  · refine (mul_le_mul_of_nonneg_left (hm.trans_eq he)
      (by norm_num [Record.ratio_lower] : 0 ≤ Record.ratio_lower)).trans_eq ?_
    norm_num [Record.ratio_lower,Record.integrated_force_bound,Record.centre_speed]
  · rw [Pulse.fluid_jac.1,mul_pow,Pulse.fluidStretch,Real.sq_sqrt (by norm_num)]
    norm_num [Record.pulse_pressure]

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.recorded_threshold
#print axioms Kasumi.FreeBoundary.Material.recorded_fields
#print axioms Kasumi.FreeBoundary.Material.recorded_probe
#print axioms Kasumi.FreeBoundary.Material.recorded_pulse
