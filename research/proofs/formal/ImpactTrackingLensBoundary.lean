import ImpactTrackingLensExterior
import ImpactTrackingLensCapillary

/-! Application access to initial and final storage, the six individual moving faces, and the conserved mechanical fluxes. All face integrals and both endpoints are evaluated before taking the balance. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Rail.AppMaterial (Inputs Legal rig vessel vortex coefficient tracking read)
open Rail.Stability (heat cap Models)
open Reinforced (material experiment)

variable {z : Inputs} (h : Legal z) {q : ℝ}


def fluidEnergy (a : Fluid) := a.P/(a.g.γ-1) + a.g.pInf + a.ρ*a.g.q

theorem fluid_internal (a : Fluid) : a.ρ * internal a = fluidEnergy a := by
  rw [internal,mul_add,mul_div_cancel₀ _ a.density.ne',fluidEnergy]

theorem gas_energy (r : Rig) :
    airEnergy r false = fluidEnergy (gasState r) ∧
    airEnergy r true = fluidEnergy ((gasState r).post r.o.d r.o.rise.le) ∧
    gasSpeed r false = r.p.M/(gasState r).ρ ∧
    gasSpeed r true = r.p.M/((gasState r).post r.o.d r.o.rise.le).ρ := by
  have he : ((gasState r).post r.o.d r.o.rise.le).P = (Crossing.down r.p).p := by
    rw [Fluid.post_P,gas_pressure,←r.pressure,r.jump]
  refine ⟨?_,?_,rfl,?_⟩
  · rw [fluidEnergy,gas_pressure]
    simp [gasState,Rail.fill,Crossing.gas,airEnergy,Rail.sideState]
  · rw [fluidEnergy,he]
    simp [gasState,Rail.fill,Crossing.gas,airEnergy,Rail.sideState,Fluid.post]
  change r.p.M / (Crossing.down r.p).m = r.p.M / ((gasState r).ρ * (gasState r).r r.o.d)
  rw [gas_ratio,show (gasState r).ρ = 1 from rfl,one_mul]

theorem material_energy (r : Rig) :
    let m := r.material false
    let post := m.post r.o.d r.o.rise.le
    layerEnergy r false = fluidEnergy m ∧ layerEnergy r true = fluidEnergy post ∧
      layerSpeed r false = m.s r.o.d ∧ layerSpeed r true = m.s r.o.d-m.v r.o.d := by
  intro m post
  refine ⟨(energy_volume r false false).symm.trans (fluid_internal m),
    (energy_volume r true false).symm.trans (fluid_internal post),?_,?_⟩
  · unfold m
    rw [(r.fits false).s]
    simp [layerSpeed,Rail.speed,Rail.initial]
  unfold m
  rw [(r.fits false).s,(r.fits false).v]
  simp [layerSpeed,Rail.speed,Rail.initial]
  ring

theorem app_endpoints (q : ℝ) :
    let r := rig h
    let c := vessel h.2.2.2
    let L := (z.length:ℝ)
    (read h q).first = initialEnergy r c L ∧
      (read h q).last = 2*L*(sectionEnergy r c false + sectionEnergy r c true) :=
  endpoint_values _ _ _ (length_pos h) (Rail.AppMaterial.packet _ _ _ _) _ _

theorem app_boundary (q : ℝ) :
    let r := rig h
    let f := vortex h
    let c := vessel h.2.2.2
    let L := (z.length:ℝ)
    let T := (z.duration:ℝ)
    let F := panel r f c (material r (coefficient z)) L T
    F 0 false = -axialFlow r f c T false ∧ F 0 true = axialFlow r f c T true ∧
    F 1 false = 0 ∧ F 1 true = topFlow r c L T ∧
    F 2 false = -sideFlow r L T ∧ F 2 true = sideFlow r L T ∧
    (read h q).exterior = exteriorFlow r f c L T := by
  intro r f c L T F
  have hp := Rail.AppMaterial.packet r (coefficient z) f c
  have hl := length_pos h
  have ht := duration_pos h
  exact ⟨(x_panel hp hl ht false).trans (neg_one_mul _),
    (x_panel hp hl ht true).trans (one_mul _),bottom_panel hp _ _,top_panel hp hl ht,
    (side_panel hp hl ht false).trans (neg_one_mul _),(side_panel hp hl ht true).trans (one_mul _),
    exterior_value hp hl ht q⟩

theorem app_capillary :
    let r := rig h
    let c := vessel h.2.2.2
    let m := experiment r (vortex h) c (material r (coefficient z))
    let A := slab 0 z.duration (tracking r c z.length)
    net m (Flow.summed .mass) A (fun _ => 1) = 0 ∧
    (∀ k, net m (Flow.summed (.impulse k)) A (fun _ => 1) =
      if k = 1 then 4*(z.length:ℝ)*z.radius*z.duration*Rim.gap c else 0) ∧
    net m (Flow.summed .energy) A (fun _ => 1) = 0 :=
  mechanical_net (Rail.AppMaterial.packet _ _ _ _) (length_pos h) (duration_pos h) (duration_le h)

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.fluid_internal
#print axioms Kasumi.Impact.Atlas.TrackingLens.gas_energy
#print axioms Kasumi.Impact.Atlas.TrackingLens.material_energy
#print axioms Kasumi.Impact.Atlas.TrackingLens.app_endpoints
#print axioms Kasumi.Impact.Atlas.TrackingLens.app_boundary
#print axioms Kasumi.Impact.Atlas.TrackingLens.app_capillary
