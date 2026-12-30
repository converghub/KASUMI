import ImpactWindowMaterial

/-! The front uses those very two solid bodies with one material and one chart, not an unrelated jump of equal magnitude. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

variable {r : Rig} {k₀ : ℝ} {S : Material}
variable (f : Profile) (c : Rim.Arc)

variable (h : MaterialConditions r k₀ S)
include h

variable (v : Models r) (x : X) (hy : x 2 < 2) (i : Bool)

theorem solid :
    Interface.SolidFront (twinBody r S false i) (twinBody r S true i) x axis r.D
      (lawFor v (factor_pos i x hy)) (entropy (phase r true false) (factor i x))
      (entropy (phase r true true) (factor i x)) := by
  have H := front v r.d (initial r) i x hy
  rw [plane_speed,branch_speed,(r.fits true).r] at H
  exact Reinforced.solid_front (h.solid false i) (h.solid true i) H

include hy in
theorem split_rate :
    Interface.Law (twinBody r S false i) (twinBody r S true i) x axis r.D
      (stressRise r - Stability.heat v) (Stability.heat v) 0 0 0 := by
  have H := moving v r.d (initial r) i x hy
  rw [plane_speed,branch_speed,(r.fits true).r,stress_power] at H
  exact Reinforced.law (h.solid false i) (h.solid true i) H

omit h in
theorem constitutive :
    Interface.isentropic (twinBody r S false i) (twinBody r S true i) x axis r.D
      (lawFor v (factor_pos i x hy)) (entropy (phase r true false) (factor i x))
      (entropy (phase r true true) (factor i x)) = stressRise r - Stability.heat v ∧
    Interface.heating (twinBody r S false i) (twinBody r S true i) x axis r.D
      (lawFor v (factor_pos i x hy)) (entropy (phase r true false) (factor i x))
      (entropy (phase r true true) (factor i x)) = Stability.heat v := by
  have a := measured_work v (factor_pos i x hy)
  have b := measured_heat v (factor_pos i x hy)
  rw [stress_power] at a
  have hm := pre_flux r.d (r.material true) (initial r) true i x (δ := r.o.d)
  rw [plane_speed] at hm
  rw [Interface.isentropic,Interface.heating]
  change Interface.rate (twinBody r S false i) x axis r.D = _ at hm
  simp only [hm,if_pos ((r.material true).Z_pos r.o.rise.le).le]
  exact ⟨a,b⟩

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.solid
#print axioms Kasumi.Impact.Atlas.Rail.Window.split_rate
#print axioms Kasumi.Impact.Atlas.Rail.Window.constitutive
