import ImpactCylinderRimSystem

/-! The specific entropy is evaluated on the translated density and effective
pressure. The heat-capacity label moves with its material coordinate. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

def labEntropy (m : Flow.State Bool) (x : X) :=
  specific (Rim.entropyEOS r c m) (m.phase i) x / Rim.thermalLabel i m (Boost.pull v x)

def heatCurrent (m : Flow.State Bool) : Current := fun k x =>
  let B := m.phase i
  mass B k x * labEntropy r c v i m x + Fin.cases 0 (B.q x) k / B.θ x

def entropyFlux := readout (flight r f c v) (heatCurrent r c v i)
def mixtureFlux := entropyFlux r f c v false + entropyFlux r f c v true

theorem thermo_frame (m : Flow.State Bool) :
    Rim.entropyEOS r c (Boost.state v m) = Rim.entropyEOS r c m := by
  simp only [Rim.entropyEOS,tag_frame]
  simp only [Boost.state,Function.comp_apply,pull_origin]
  rfl

theorem entropy_frame (m : Flow.State Bool) (x : X) :
    labEntropy r c v i (Boost.state v m) x = Rim.specificEntropy r c i m (Boost.pull v x) := by
  rw [labEntropy,thermo_frame]
  simp only [Rim.specificEntropy,specific,Rim.thermalLabel,Boost.state,Boost.body,
    Function.comp_apply,pull_origin]

theorem heat_current_frame (m : Flow.State Bool) :
    heatCurrent r c v i (Boost.state v m) = Boost.carry v (Rim.entropyCurrent r c i m) := by
  funext k x
  simp only [heatCurrent,entropy_frame,Rim.entropyCurrent]
  simp only [Boost.state,Boost.mass_body]
  simp only [Boost.carry,Rim.entropyCurrent,Boost.body,Function.comp_apply,
    Fin.cases_zero,zero_div,add_zero]
  ring

theorem entropy_flux_frame :
    entropyFlux r f c v i = Boost.carry v (Rim.entropyFlux r f c i) :=
  Boost.readout_mesh v (spatial r f c) (heat_current_frame r c v i)

theorem mixture_flux_frame :
    mixtureFlux r f c v = Boost.carry v (Rim.mixtureFlux r f c) := by
  rw [mixtureFlux,entropy_flux_frame,entropy_flux_frame,Rim.mixtureFlux]
  funext k x
  simp only [Pi.add_apply,Boost.carry]
  ring

theorem integral_frame (C : Current) (φ : Scalar) :
    (∫ x, Wedge.work (φ ∘ Boost.pull v) (Boost.carry v C) x) = ∫ x, Wedge.work φ C x := by
  simp only [Boost.work_carry]
  exact Boost.pull_integral _ _

theorem entropy_integral (φ : Scalar) :
    (∫ x, Wedge.work (φ ∘ Boost.pull v) (entropyFlux r f c v i) x) =
      ∫ x, Wedge.work φ (Rim.entropyFlux r f c i) x := by
  rw [entropy_flux_frame,integral_frame]

theorem mixture_integral (φ : Scalar) :
    (∫ x, Wedge.work (φ ∘ Boost.pull v) (mixtureFlux r f c v) x) =
      ∫ x, Wedge.work φ (Rim.mixtureFlux r f c) x := by
  rw [mixture_flux_frame,integral_frame]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.thermo_frame
#print axioms Kasumi.Impact.Atlas.Cylinder.entropy_frame
#print axioms Kasumi.Impact.Atlas.Cylinder.heat_current_frame
#print axioms Kasumi.Impact.Atlas.Cylinder.entropy_flux_frame
#print axioms Kasumi.Impact.Atlas.Cylinder.mixture_flux_frame
#print axioms Kasumi.Impact.Atlas.Cylinder.integral_frame
#print axioms Kasumi.Impact.Atlas.Cylinder.entropy_integral
#print axioms Kasumi.Impact.Atlas.Cylinder.mixture_integral
