import ImpactTrackingLensSlipEntropy
import ImpactTrackingLensConductive

/-! Normalized transverse entropy flux. Its height derivative is exactly the physical heat source over temperature plus the Fourier production, including exchange of energy between streams. -/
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


variable (b : Bool)

def conductive (r : Rig) (i b : Bool) (t y : ℝ) :=
  (r.d.ν-Rail.modulus r.d b*t)*r.d.α^2*y^3/3 +
    (1-sign i*r.d.ξ)*Rail.drift r.d t^2*y +
    r.d.ν*r.d.α*Rail.offset r.d b + Rail.modulus r.d b*t*r.d.α^2/3

def supply (r : Rig) (i b : Bool) (t y : ℝ) :=
  (r.d.ν-Rail.modulus r.d b*t)*(r.d.α*y)^2 + (1-sign i*r.d.ξ)*Rail.drift r.d t^2

def entropyPrimitive (r : Rig) (i b : Bool) (t y : ℝ) :=
  conductive r i b t y / (4-y+sign i)

def generated (r : Rig) (i b : Bool) (t y : ℝ) :=
  (supply r i b t y * (4-y+sign i) + conductive r i b t y)/(4-y+sign i)^2

theorem conductive_derivative (t y : ℝ) :
    HasDerivAt (conductive r i b t) (supply r i b t y) y := by
  have h := hasDerivAt_id' y
  apply ((((((h.pow 3).const_mul ((r.d.ν-Rail.modulus r.d b*t)*r.d.α^2)).div_const 3).add
    (h.const_mul ((1-sign i*r.d.ξ)*Rail.drift r.d t^2))).add_const
    (r.d.ν*r.d.α*Rail.offset r.d b)).add_const (Rail.modulus r.d b*t*r.d.α^2/3)).congr_deriv
  unfold supply
  ring

theorem entropy_derivative (t y : ℝ) (hy : y ≤ 2) :
    HasDerivAt (entropyPrimitive r i b t) (generated r i b t y) y := by
  apply ((conductive_derivative r i b t y).div
    (((hasDerivAt_id' y).const_sub 4).add_const (sign i)) (weight_pos i y hy).ne').congr_deriv
  unfold generated
  ring

theorem generated_cont (t : ℝ) {a e : ℝ} (he : e ≤ 2) :
    ContinuousOn (generated r i b t) (Icc a e) := by
  unfold generated supply conductive
  exact ContinuousOn.div (by fun_prop) (by fun_prop)
    (fun y hy => (sq_pos_of_pos (weight_pos i y (hy.2.trans he))).ne')

theorem generated_integral (t : ℝ) {a e : ℝ} (ha : a ≤ e) (he : e ≤ 2) :
    (∫ y in Ioc a e, generated r i b t y) =
      entropyPrimitive r i b t e - entropyPrimitive r i b t a := by
  have hc : ContinuousOn (generated r i b t) (uIcc a e) := by
    rw [uIcc_of_le ha]
    exact generated_cont r i b t he
  rw [←intervalIntegral.integral_of_le ha]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => entropy_derivative r i b t y
      (by rw [uIcc_of_le ha] at hy; exact hy.2.trans he)) hc.intervalIntegrable

theorem layer_production (same : r.material true = r.material false) (x : X) (hy : x 2 ≤ 2) :
    Rim.volumeEntropy i (Rail.layers r b j) x =
      massTemp r j * generated r i b (x 0) (x 2) := by
  let a := Rail.phase r b j
  let B := Rail.body r.d a (Rail.speed r j) (Rail.stretchJ r j) b i
  have hm : Rail.phase r b j = Rail.phase r false j := by cases b <;> simp only [Rail.phase,same]
  have hd : (∑ k : Axis, B.q x k * dx k.succ B.θ x) =
      a.ρ * conductive r i b (x 0) (x 2) * (-temperature a) := by
    rw [Fin.sum_univ_three]
    change 0*_ + B.q x 1 * dx 2 B.θ x + 0*_ = _
    rw [zero_mul,zero_add,zero_mul,add_zero]
    unfold B
    rw [Rail.temp_dx]
    simp only [basis,Pi.single_eq_same,mul_one]
    rfl
  change Rim.thermalSupply i (Rail.pair r.d a (Rail.speed r j) (Rail.stretchJ r j) b) x /
    B.θ x - (∑ k : Axis, B.q x k * dx k.succ B.θ x)/(B.θ x)^2 = _
  rw [hd,Rim.layer_supply,massTemp,←hm,←Rail.phase_density r b j]
  change a.ρ * supply r i b (x 0) (x 2) / (temperature a * (4-x 2+sign i)) -
    a.ρ * conductive r i b (x 0) (x 2) * (-temperature a) /
      (temperature a * (4-x 2+sign i))^2 = a.ρ / temperature a * _
  have hw := weight_pos i (x 2) hy
  have ht := temperature_pos a
  unfold generated
  field_simp
  ring

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.conductive_derivative
#print axioms Kasumi.Impact.Atlas.TrackingLens.entropy_derivative
#print axioms Kasumi.Impact.Atlas.TrackingLens.generated_cont
#print axioms Kasumi.Impact.Atlas.TrackingLens.generated_integral
#print axioms Kasumi.Impact.Atlas.TrackingLens.layer_production
