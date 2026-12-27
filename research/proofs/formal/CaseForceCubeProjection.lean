import CaseForceCubeForce
import CaseForceCubePair

/-! The graph's least correction and both linear force readings in physical
flux units. The exterior balance is included in the constrained minimum,
but only volume elements enter the continuity diagnostic. -/
noncomputable section
namespace Kasumi.CaseForce.Cube
open Kasumi.PressureWork

def leastFlux := (scale:ℝ)⁻¹ • exact cube admissible
def demand (i : Cell) := decode (cube.b i)

theorem graph_certificate :
    B (model cube admissible) (exact cube admissible) = vec cube.b ∧
    (∀ f, B (model cube admissible) f = vec cube.b →
      (sqN (R (model cube admissible)) f ≤
        sqN (R (model cube admissible)) (exact cube admissible) ↔ exact cube admissible = f)) ∧
    0 < before cube admissible ∧ after cube admissible < 0 := by
  obtain ⟨hb,hu,hs⟩ := certified cube admissible graph_ok (accept_sign cube signs_ok)
  have hn (x : Vec Edge) : sqN (R (model cube admissible)) (-x) =
      sqN (R (model cube admissible)) x := by simp [sq_sum]
  refine ⟨hb,fun f hf => ?_,hs⟩
  simpa only [origin,zero_sub,hn] using hu f hf

theorem load_units : demand = (scale:ℝ)⁻¹ • vec cube.b := by
  funext i
  rw [demand,decode,div_eq_mul_inv,mul_comm]
  rfl

theorem feasible : B (model cube admissible) leastFlux = demand := by
  rw [leastFlux,map_smul,graph_certificate.1,load_units]

theorem least_correction (u : Vec Edge) (h : B (model cube admissible) u = demand) :
    sqN (R (model cube admissible)) u ≤ sqN (R (model cube admissible)) leastFlux ↔
    leastFlux = u := by
  have hu : B (model cube admissible) ((scale:ℝ) • u) = vec cube.b := by
    rw [map_smul,h,load_units,smul_inv_smul₀ scale_pos.ne']
  constructor
  · intro hk
    have ht := mul_le_mul_of_nonneg_left hk (sq_nonneg (scale:ℝ))
    rw [←sq_scale,←sq_scale,leastFlux,smul_inv_smul₀ scale_pos.ne'] at ht
    exact (inv_smul_eq_iff₀ scale_pos.ne').mpr ((graph_certificate.2.1 _ hu).mp ht)
  · rintro rfl
    exact le_rfl

theorem residual_zero (i : Fin 116) : residual leastFlux i = 0 := by
  rw [residual,feasible,demand,sub_self]

theorem physical_component (c : Input Cell Edge) (hw : valid c) (u : Vec Edge)
    (he : exact c hw = exact cube admissible) :
    component c hw u =
      dot Edge ((unitL:ℝ)⁻¹ • vec c.l) (u - leastFlux) := by
  have h : (scale:ℝ) • (u - leastFlux) = (scale:ℝ) • u - exact c hw := by
    rw [smul_sub,leastFlux,smul_inv_smul₀ scale_pos.ne',he]
  rw [component,←h,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,denom,
      Int.cast_mul,div_eq_mul_inv,mul_inv]
  have hi := mul_inv_cancel₀ scale_pos.ne'
  linear_combination (dot Edge (vec c.l) (u - leastFlux) * (unitL:ℝ)⁻¹) * hi

theorem readings (u : Vec Edge) :
    drag u = dot Edge ((unitL:ℝ)⁻¹ • vec cube.l) (u - leastFlux) ∧
    side u = dot Edge ((unitL:ℝ)⁻¹ • vec lateral.l) (u - leastFlux) :=
  ⟨physical_component cube admissible u rfl,physical_component lateral admissible u same_projection⟩

end Kasumi.CaseForce.Cube

#print axioms Kasumi.CaseForce.Cube.graph_certificate
#print axioms Kasumi.CaseForce.Cube.load_units
#print axioms Kasumi.CaseForce.Cube.feasible
#print axioms Kasumi.CaseForce.Cube.least_correction
#print axioms Kasumi.CaseForce.Cube.residual_zero
#print axioms Kasumi.CaseForce.Cube.physical_component
#print axioms Kasumi.CaseForce.Cube.readings
