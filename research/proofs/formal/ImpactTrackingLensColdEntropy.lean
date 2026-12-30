import ImpactTrackingLensEnergy

/-! The cold normal entropy current uses local mass flux N/f. The pressure offset cancels from the entropy jump on the lower liquid shock. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

open Rail.AppMaterial (tracking)
open Film (sign)
variable (r : Rig) (f : Profile) (c : Arc) (i j : Bool) {T L : ℝ}


def coldJump (r : Rig) := (gasState r).σ r.o.d

theorem compression_entropy (x : X) :
    Rim.coldEntropy f r.p (Crossing.down r.p) x -
      Rim.coldEntropy f r.p (Crossing.up r.p) x = coldJump r := by
  have hu := (sq_pos_of_pos (f.pos (x 2))).ne'
  have hd := (Crossing.down r.p).density.ne'
  have hm := (Crossing.down r.p).pressure.ne'
  have hp := (Crossing.up r.p).pressure.ne'
  rw [coldJump,Fluid.σ,Jump.entropy,(gasState r).ratio r.o.rise.le,gas_ratio,Fluid.τ,
    gas_pressure,←r.pressure,r.jump,r.pressure,Real.log_div hm hp]
  simp only [Rim.coldEntropy,Crossing.density,Real.log_div hd hu,
    show (Crossing.up r.p).m = 1 from rfl,Real.log_div one_ne_zero hu,Real.log_one,
    show (gasState r).g.γ = r.p.γ from rfl]
  ring

theorem cold_normal (x : X) :
    normal (fun s => Rim.coldCurrent f r.p s r.D) (shock r.D) (Rail.sideState r j) x =
      r.p.M / f.u (x 2) * Rim.coldEntropy f r.p (Rail.sideState r j) x := by
  have hs := FrontHeat.mass_shift Crossing.ν (Crossing.shift r.D) 0
    (Crossing.base f (Rail.sideState r j) x)
  rw [Crossing.shift_rate,Crossing.normal_mass,gas_flux_speed,gasSpeed,
    mul_div_cancel₀ _ (Rail.sideState r j).density.ne'] at hs
  rw [Rim.cold_normal,FrontHeat.entropyFlux,Crossing.moving,hs]
  change _ * (1 * Rim.coldEntropy f r.p (Rail.sideState r j) x) = _
  rw [one_mul]

theorem cold_difference (x : X) :
    normal (fun s => Rim.coldCurrent f r.p s r.D) (shock r.D) (Rail.sideState r true) x -
    normal (fun s => Rim.coldCurrent f r.p s r.D) (shock r.D) (Rail.sideState r false) x =
      r.p.M * coldJump r * (f.u (x 2))⁻¹ := by
  rw [cold_normal,cold_normal,←mul_sub]
  change _ * (Rim.coldEntropy f r.p (Crossing.down r.p) x -
    Rim.coldEntropy f r.p (Crossing.up r.p) x) = _
  rw [compression_entropy]
  ring

def entropyLayer (r : Rig) (i b : Bool) (y : ℝ) :=
  (r.material b).production r.o.d / (4-y+sign i)

def entropyAir (r : Rig) (f : Profile) (y : ℝ) :=
  r.p.M * coldJump r * (f.u y)⁻¹

theorem shock_entropy_trace (y : Vec) :
    jump (Rim.entropyCurrent r c i) (Rim.longitudinalFace r f c y) =
      stackValue c (entropyAir r f) (entropyAir r f)
        (entropyLayer r i false) (entropyLayer r i true) (y 2,y 1) := by
  change normal (Rim.entropyCurrent r c i) (shock r.D)
    (near (shock r.D) 1 (Rim.stack r f c true) y) (face (shock r.D) y) -
    normal (Rim.entropyCurrent r c i) (shock r.D)
      (near (shock r.D) (-1) (Rim.stack r f c false) y) (face (shock r.D) y) = _
  have hh : face (shock r.D) y 2 = y 1 := ins_other _ _ y 1
  simp only [stackValue,ite_self]
  rw [Rim.adjacent,Rim.adjacent]
  split
  · rename_i he
    rw [normal,normal,(Rim.liquid_current f r c i true).2,(Rim.liquid_current f r c i false).2,
      if_pos (hh ▸ (Rim.below c _ he).le : y 1 ≤ 0)]
    exact cold_difference r f _
  rw [Rail.adjacent,Rail.adjacent,hh]
  split
  · rw [normal,normal,(Rim.air_current f r c i true).2,(Rim.air_current f r c i false).2]
    exact cold_difference r f _
  split <;> exact Rim.layer_front _ _ _ _ _

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.compression_entropy
#print axioms Kasumi.Impact.Atlas.TrackingLens.cold_normal
#print axioms Kasumi.Impact.Atlas.TrackingLens.cold_difference
#print axioms Kasumi.Impact.Atlas.TrackingLens.shock_entropy_trace
