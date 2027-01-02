import medium_rv_moment
import medium_rv_grid_limit

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
open Set Filter
open scoped Topology NNReal


open Radial
variable {d : LoadModel} {c a κ : ℝ} {F : ℝ → ℝ}

def storage (d : LoadModel) (c a κ β s : ℝ) (F : ℝ → ℝ) (t : ℝ) :=
  gasTotal c a κ F (t-1) - gasInternal c a κ (t-1) +
    shellStore d (Radial.scale c (t-1)) (c*(t-1)) + d.ρs*d.A*(sleeveSpeed d β s t)^2/2

def excess (c a κ t : ℝ) :=
  gasInternal c a κ (t-1) - Radial.scale c (-1) / Radial.scale c (t-1) * gasInternal c a κ (-1)

def released (c κ : ℝ) (F : ℝ → ℝ) (t Z : ℝ) :=
  ∫ y in (0:ℝ)..t, ∫ r in (0:ℝ)..Real.sqrt (Radial.scale c (y-1)),
    r * (κ * (gasDiv c F (y-1) r 0 Z)^2)

theorem interior_gas (hc : 0 < c) (ha : c/2+4*κ*c^2/3 < a) (hk : 0 ≤ κ)
    (hF : Differentiable ℝ F) {t X Y : ℝ} (ht : 0 ≤ t)
    (hxy : X^2 + Y^2 ≤ Radial.scale c (t-1)) (Z : ℝ) :
    GasPoint c a κ F (t-1) X Y Z := by
  refine gas_point_on hc hk hF ?_ hxy Z
  have hu := (show Odd 3 from ⟨1,rfl⟩).pow_le_pow.mpr (show (-1:ℝ) ≤ t-1 by linarith)
  linarith only [ha,mul_le_mul_of_nonneg_left hu (show 0 ≤ 4*κ*c^2 by positivity)]

theorem physical_contact (hd : ShellPositive d) (hb : 0 < d.b) (hc : 0 < c)
    (a κ β s t : ℝ) :
    let Q := fun r => Radial.scale c (r-1)
    let H := fun r => c*(r-1)
    let P := effective c a κ (t-1) (1/2)
    ∃ T U, LoadBalance d (Q t) (H t) c P (P - Radial.exterior d c a κ (t-1)) T U ∧
      ShellLocal d Q H t c T U ∧ SleeveLaws d (Q t) β s t := by
  dsimp only
  obtain ⟨T,U,h,_,_⟩ := continuous_contact hd hb hc a κ β s (t-1)
  have hu := (hasDerivAt_id' t).sub_const 1
  refine ⟨T,U,h,shell_local (q := fun r => Radial.scale c (r-1))
    (h := fun r => c*(r-1)) hd (scale_pos hc _) ?_ ?_ h,sleeve_laws hd hb (scale_pos hc _) β s t⟩
  · exact ((gas_scale_rate c _).comp t hu).congr_deriv (by ring)
  · exact (hu.const_mul c).congr_deriv (by ring)

theorem storage_rate (hd : ShellPositive d) (hc : 0 < c)
    (hF : Continuous F) (a κ β s t : ℝ) :
    HasDerivAt (storage d c a κ β s F)
      (-Radial.exterior d c a κ (t-1)*(c*(t-1))+β*s*(sleeveSpeed d β s t+s)-
       gasCompression c a κ (t-1) - ∑ i, powers d c κ β s (t-1) i) t := by
  have hu := (hasDerivAt_id' t).sub_const 1
  have h := ((continuous_mechanical_rate hd hc hF a κ β s (t-1)).sub
    (sleeve_power hd β s (t-1))).comp t hu
  have he := h.add (sleeve_power hd β s t)
  simp only [Pi.sub_apply,Function.comp_def,continuousMechanical,add_sub_cancel_right] at he
  exact he.congr_deriv (by ring)

theorem excess_formula (hc : 0 < c) (a κ t : ℝ) :
    excess c a κ t = 2*κ*c^2*((1+(t-1)^3)/(3*Radial.scale c (t-1))) := by
  have hi := scale_pos hc (-1)
  have ht := scale_pos hc (t-1)
  rw [excess,gas_internal_value,gas_internal_value]
  field_simp
  ring

theorem released_formula (hc : 0 < c) (κ : ℝ) (F : ℝ → ℝ) (t Z : ℝ) :
    released c κ F t Z = 2*κ*c^2 * ∫ r in (-1:ℝ)..(t-1), weight c r := by
  have h (r : ℝ) : κ*(2*c*r)^2 / (2*Radial.scale c r) = 2*κ*c^2 * weight c r := by
    unfold weight
    ring
  simp_rw [released,gas_heat_integral hc,h]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right,zero_sub]

theorem continuum_gap (hc : 0 < c) (a κ : ℝ) (F : ℝ → ℝ) (t Z : ℝ) :
    excess c a κ t - released c κ F t Z = 2*κ*c^2*gap c (t-1) := by
  rw [excess_formula hc,released_formula hc,gap,mul_sub]

theorem grid_gap (n : ℕ) (hd : ShellPositive d) (hb : 0 < d.b) (hc : 0 < c)
    (hk : 0 ≤ κ) (a : ℝ) (F : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (Z : ℝ) :
    HeatPath.bias (shifted n hd hb hc hk a) (state n c a κ 0) (state n c a κ) t t =
      excess c a κ t - released c κ F t Z := by
  rw [shifted_bias n hd hb hc hk a t ht,continuum_gap hc]
  rfl

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.interior_gas
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.physical_contact
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.storage_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.excess_formula
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.released_formula
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.continuum_gap
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Rebound.grid_gap
