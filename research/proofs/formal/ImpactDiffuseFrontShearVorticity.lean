import ImpactDiffuseFrontShearCurl

/-!
Eulerian curl transmission. The traces of the velocity are continuous in both tangential
directions. The tangential curl is amplified by the same factor as the density. This holds
pointwise along the shock for every pair of C¹ signals, including at their zeros.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (j : Bool) (x : X)

def curl (b : Body) (z : X) : Vec :=
  ![grad b z 2 1 - grad b z 1 2,
    grad b z 0 2 - grad b z 2 0,
    grad b z 1 0 - grad b z 0 1]

def incident (t : ℝ) :=
  D.c*(deriv P.minus.value t / slow D - deriv P.plus.value t / fast D)

theorem classical_curl :
    curl (body D P j) x = ![0,-dx 1 (velocityZ D P j) x,0] := by
  simp +decide [curl,gradient]

theorem profile :
    curl (body D P j) x 1 =
      (stretchX D j)⁻¹ * (D.c*(
        deriv P.minus.value (phase D j (slow D) x) / slow D -
        deriv P.plus.value (phase D j (fast D) x) / fast D)) := by
  rw [classical_curl]
  change -dx 1 (velocityZ D P j) x = _
  rw [velocityZ_dx,signal_space,signal_space]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem curl_trace (hx : OnPlane D x) :
    curl (body D P j) x = ![0,(stretchX D j)⁻¹ * incident D P (x 0),0] := by
  have h := profile D P j x
  rw [phase_trace D j _ x hx,phase_trace D j _ x hx,classical_curl] at h
  rw [classical_curl]
  exact congrArg (fun v => ![(0:ℝ),v,0]) h

theorem upstream (hx : OnPlane D x) :
    curl (body D P false) x 1 = incident D P (x 0) := by
  simp [curl_trace D P _ x hx,stretchX]

theorem downstream (hx : OnPlane D x) :
    curl (body D P true) x 1 = D.r * incident D P (x 0) := by
  simp [curl_trace D P _ x hx,stretchX]

theorem amplification (hx : OnPlane D x) :
    curl (body D P true) x = D.r • curl (body D P false) x := by
  rw [curl_trace D P _ x hx,curl_trace D P _ x hx]
  funext i
  fin_cases i <;> simp +decide [stretchX]

theorem specific_curl (hx : OnPlane D x) :
    Interface.volume (body D P j) x * curl (body D P j) x 1 = incident D P (x 0) := by
  rw [volume_eq,curl_trace D P _ x hx]
  change stretchX D j * ((stretchX D j)⁻¹ * incident D P (x 0)) = _
  rw [←mul_assoc,mul_inv_cancel₀ (stretch_pos D j).ne',one_mul]

theorem strict_gain (hx : OnPlane D x) (h : curl (body D P false) x 1 ≠ 0) :
    |curl (body D P false) x 1| < |curl (body D P true) x 1| := by
  rw [amplification D P x hx,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos D.r_pos]
  exact lt_mul_of_one_lt_left (abs_pos.mpr h) D.r_gt

theorem deformation (hx : OnPlane D x) :
    stretch (grad (body D P j) x) ((body D P j).F x) 2 0 = -incident D P (x 0) := by
  rw [←specific_curl D P j x hx,stretch_rate,if_pos ⟨rfl,rfl⟩,volume_eq,classical_curl]
  change _ = -(stretchX D j * -dx 1 (velocityZ D P j) x)
  ring

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.classical_curl
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.profile
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.curl_trace
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.upstream
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.downstream
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.amplification
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.specific_curl
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.strict_gain
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.deformation
