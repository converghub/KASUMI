import ImpactCylinderRimAccuracy

/-! The four non-front heat totals in a rectangular chamber. They are
independent of the profile on the gas side. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

def fade (T : ℝ) := 1 - Real.exp (-T)^2

theorem fade_pos {T : ℝ} (hT : 0 < T) : 0 < fade T := by
  have he := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT)
  have hs := (sq_lt_sq₀ (Real.exp_pos _).le zero_le_one).mpr he
  exact sub_pos.mpr (hs.trans_eq (one_pow _))

theorem layer_time (T : ℝ) (hT : 0 < T) :
    (∫ t, (Ioo 0 T).indicator (layerWeight r j) t) =
      2 * r.d.α^2 * (r.d.ν*T - Rail.modulus r.d j * T^2/2) := by
  let F := fun t => 2*r.d.α^2 * (r.d.ν*t - Rail.modulus r.d j*t^2/2)
  have hd (t : ℝ) : HasDerivAt F (layerWeight r j t) t := by
    apply ((((hasDerivAt_id' t).const_mul r.d.ν).sub ((((hasDerivAt_id' t).pow 2).const_mul
      (Rail.modulus r.d j)).div_const 2)).const_mul (2*r.d.α^2)).congr_deriv
    simp [layerWeight]
    ring
  have hc : Continuous (layerWeight r j) := by unfold layerWeight; fun_prop
  rw [integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  simp [F]

variable {r} {T a b : ℝ}

theorem chamber_laws (hD : r.D = 0) (h : a < b) (hT : 0 < T) :
    let m := report r f c v T a b
    let B := blockMass r a b
    m.drag = B * fade T * r.d.W^2 ∧
    m.fluid = B * r.d.ν * T * r.d.α^2 / 3 ∧
    m.solid = B * (r.d.ν*T-r.d.k*T^2/2) * r.d.α^2 * 7/3 ∧
    m.slip = B * r.d.ν * T * r.d.α * r.d.V := by
  dsimp only
  obtain ⟨_,_,hf,hs,hl⟩ := flat_channels f v (T:=T) (a:=a) (b:=b) c hD
  obtain ⟨_,hf',hs'⟩ := rectangle_moments c
  refine ⟨?_,?_,?_,?_⟩
  · rw [drag_mass f v c hD h hT,fade,Rail.drift]
    ring
  · rw [← hf]
    change Flow.component (Rail.mesh r f) (fun m => Coupled.loss m false) _ = _
    rw [volume_loss f c false rectangular hD h,hf',sectionScale,layer_time r _ _ hT]
    simp [Rail.modulus,blockMass]
    ring
  · rw [← hs]
    change Flow.component (Rail.mesh r f) (fun m => Coupled.loss m true) _ = _
    rw [volume_loss f c true rectangular hD h,hs',sectionScale,layer_time r _ _ hT]
    simp [Rail.modulus,blockMass]
    ring
  rw [← hl,Rail.slip_integral,seam_formula c false rectangular hD hT h,
    seam_formula c true rectangular hD hT h]
  simp only [rectangular,blockMass,Rail.frictionHeat]
  ring

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.fade_pos
#print axioms Kasumi.Impact.Atlas.Cylinder.layer_time
#print axioms Kasumi.Impact.Atlas.Cylinder.chamber_laws
