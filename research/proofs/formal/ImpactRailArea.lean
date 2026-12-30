import ImpactRailObserve

/-! Actual area integrals for shock and slip. The two pieces of the
sliding contact are cut by the same front that produces shock heat. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Crossing (Profile Params Side up down)
open Curved (shock)

variable (r : Rig) (f : Profile) (b i j : Bool) (x : X)

variable (φ : Scalar)

def cutTrace := (side (shock r.D) (if j then 1 else (-1 : ℝ))).indicator φ
def seamPart := area (plane 1) (fun _ => 2 * frictionHeat r j) (cutTrace r j φ)

theorem stack_surface (h : Flow.Rates → ℝ) (hz : h Flow.silent = 0) :
    surface (stack r f j) (surfaceRate r f h) φ =
      area (plane 1) (fun _ => 2 * h (slipRate r j)) φ := by
  have hs (y : Vec) : surfaceRate r f h (slipFace r j y) = 2 * h (slipRate r j) := by
    simp [surfaceRate,Fintype.sum_bool,slip_load,two_mul]
  have hf (y : Vec) : surfaceRate r f h (freeFace r f j y) = 0 := by
    simp [surfaceRate,free_load,hz]
  have hy (y : Vec) : face (plane 1) y ∈ side (plane 0) 1 := by
    simp [side,plane_level,plane_height]
  conv_lhs =>
    rw [stack,surface_split,surface_leaf,zero_add]
    lhs; rw [top,surface_split,surface_leaf,surface_leaf,zero_add,zero_add]
  change area (plane 1) (fun y => surfaceRate r f h (slipFace r j y))
    ((side (plane 0) 1).indicator φ) +
    area (plane 0) (fun y => surfaceRate r f h (freeFace r f j y)) φ = _
  simp [area,hs,hf,indicator_of_mem (hy _)]

theorem wave_surface (h : Flow.Rates → ℝ) (hz : h Flow.silent = 0)
    (hs : ∀ l, h (slipRate r l) = 0) :
    surface (mesh r f) (surfaceRate r f h) φ =
      area (shock r.D) (fun y => 2 * h (wave r f (face (shock r.D) y))) φ := by
  rw [mesh,surface_split,stack_surface _ _ _ _ h hz,stack_surface _ _ _ _ h hz]
  have he : surfaceRate r f h ∘ meet (shock r.D) (stack r f false) (stack r f true) =
      fun y => 2 * h (wave r f (face (shock r.D) y)) := by
    funext y
    change surfaceRate r f h (longitudinalFace r f y) = _
    simp [surfaceRate,front_load,Fintype.sum_bool,two_mul]
  rw [he]
  simp [hs,area]

theorem shock_integral :
    heats r f φ 0 =
      area (shock r.D) (fun y => 2 * (wave r f (face (shock r.D) y)).shock) φ :=
  wave_surface r f φ _ rfl (fun _ => one_mul _)

theorem slip_integral :
    heats r f φ 4 = seamPart r false φ + seamPart r true φ := by
  change surface (mesh r f) (surfaceRate r f Flow.Rates.slip) φ = _
  have hz : Flow.silent.slip = 0 := rfl
  have he : surfaceRate r f Flow.Rates.slip ∘
      meet (shock r.D) (stack r f false) (stack r f true) = 0 := by
    funext y
    change surfaceRate r f Flow.Rates.slip (longitudinalFace r f y) = _
    simp only [surfaceRate,front_load,wave]
    split_ifs <;> simp [Curved.waveRate,Flow.physical,frontRate]
  rw [mesh,surface_split,stack_surface _ _ _ _ _ hz,stack_surface _ _ _ _ _ hz,he]
  simp [seamPart,cutTrace,slipRate,Flow.physical,area]

theorem work_integral :
    work r f φ =
      area (shock r.D) (fun y => 2 * (wave r f (face (shock r.D) y)).work) φ := by
  have hw : bulk (mesh r f) Coupled.compression = 0 := by
    funext z
    exact every_select (regions r f (P := fun m => Coupled.compression m z = 0)
      (fun n => (air_rates r f n z).2.2) (fun l n => layer_work r l n z)) z
  rw [work,Flow.work,Flow.component,hw,show volumeTerm 0 φ = 0 by simp [volumeTerm],zero_add]
  exact wave_surface r f φ _ rfl (fun _ => one_mul _)

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.stack_surface
#print axioms Kasumi.Impact.Atlas.Rail.wave_surface
#print axioms Kasumi.Impact.Atlas.Rail.shock_integral
#print axioms Kasumi.Impact.Atlas.Rail.slip_integral
#print axioms Kasumi.Impact.Atlas.Rail.work_integral
