import ImpactRangeStiffness

/-! A scalar condition for the complete horizon with a known spring and viscosity. Two upper bounds on accumulated squared shear correspond to the thermal and stretch tests. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Realization
open Coupled MeasureTheory Set Filter
open scoped Topology

open Cylinder
open Crossing (Profile Params)
open Rail (Rig Drive)
open Rim (Arc)

variable {f g : Profile} {S : Set ℝ} {μ : Measure ℝ} {h : ℝ}

variable {r q : Rig} {c : Arc} {T a b M N ω ρ : ℝ} {v : Vec} {x : Channels}

variable {B J Q A : ℝ} {d : Drive}

variable {ν k ξ L D : ℝ}


theorem thermal_test (hl : Line T ν k x) (hν : 0 < ν) (hT : 0 < T) (hf : 0 < x 2) :
    1200*ν*demand x^2 ≤ 49*B*T*Q^2*x 2 ↔ 300*T*x 2*k^2 ≤ B*ν*Q^2 := by
  have hu : 0 < 49*T*x 2 := by positivity
  rw [←mul_le_mul_iff_of_pos_left hν]
  conv_rhs => rw [←mul_le_mul_iff_of_pos_left hu]
  have he : ν*(1200*ν*demand x^2) = 49*T*x 2*(300*T*x 2*k^2) := by
    rw [show ν*(1200*ν*demand x^2) = 300*(2*ν*demand x)^2 by ring,
      show 2*ν*demand x = _ from hl]
    ring
  rw [he,show ν*(49*B*T*Q^2*x 2) = 49*T*x 2*(B*ν*Q^2) by ring]

theorem adequate (hl : Line T ν k x) (hB : 0 < B) (hν : 0 < ν) (hk : 0 < k)
    (hT : 0 < T) (hf : 0 < x 2) (hq : k*J^2 ≤ Q)
    (hs : 300*T*x 2 ≤ B*ν*J^4) : Budget B T J Q ν x := by
  refine ⟨hs,(thermal_test hl hν hT hf).mpr ?_⟩
  have he := (sq_le_sq₀ (show 0 ≤ k*J^2 by positivity)
    ((show 0 ≤ k*J^2 by positivity).trans hq)).mpr hq
  apply (mul_le_mul_of_nonneg_right hs (sq_nonneg k)).trans
  rw [show B*ν*J^4*k^2 = B*ν*(k*J^2)^2 by ring]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem line_ratio (hν : 0 < ν) (hf : 0 < x 2) :
    Line T ν k x ↔ demand x/(x 2) = (7*k/(2*ν))*T := by
  rw [div_mul_eq_mul_div,div_eq_div_iff hf.ne' (by positivity)]
  exact ⟨fun h => by rw [mul_comm (demand x)]; exact h,
    fun h => by rw [mul_comm (demand x)] at h; exact h⟩

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.thermal_test
#print axioms Kasumi.Impact.Atlas.Realization.adequate
#print axioms Kasumi.Impact.Atlas.Realization.line_ratio
