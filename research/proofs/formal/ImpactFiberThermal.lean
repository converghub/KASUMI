import ImpactFiberCoercive
import ImpactRailHeat

/-! The label of a material point is held fixed while varying entropy
and deformation. The reference mass density is the current density times
J. Completing the thermal square yields a positive Schur complement
independent of the heat-capacity label. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled Filter Topology PhaseAffine CrystalStability

variable (f : Fluid) {h : ℝ} (hh : 0 < h)

def volLine (r t : ℝ) := f.ρ⁻¹ + t * (r * f.ρ⁻¹)

def adLine (h r c t : ℝ) := adiabat f.g h (entropy f h + t*c) (volLine f r t)

def heatLine (r c t : ℝ) :=
  (thermalEOS f.g hh).U (volLine f r t) (entropy f h + t*c)

def heatSlope (h r c t : ℝ) :=
  (f.g.pInf - adLine f h r c t) * (r * f.ρ⁻¹) +
    adLine f h r c t * volLine f r t / (f.g.γ - 1) * (c*h/f.g.cv)

def thermalSquare (h r c : ℝ) :=
  f.P * f.ρ⁻¹ / (f.g.γ - 1) * (c*h/f.g.cv - (f.g.γ - 1)*r)^2

def volumeModulus (J : ℝ) := f.P * f.ρ⁻¹ / J^2

def rankLine (k J G : ℝ) (a b : Vec) (c t : ℝ) :=
  let F := variation (tilt J G) a b t
  reinforced k F + (thermalEOS f.g hh).U (jac F / (f.ρ*J)) (entropy f h + t*c)

theorem ad_deriv (h r c t : ℝ) (ht : 0 < volLine f r t) :
    HasDerivAt (adLine f h r c)
      (adLine f h r c t * (c*h/f.g.cv - f.g.γ * ((r*f.ρ⁻¹)/volLine f r t))) t := by
  have hv : HasDerivAt (volLine f r) (r*f.ρ⁻¹) t := affine_rate _ _ _
  have hs := ((affine_rate (entropy f h) c t).mul_const h).div_const f.g.cv
  exact (hs.sub ((hv.log ht.ne').const_mul f.g.γ)).exp

theorem heat_deriv (r c t : ℝ) (ht : 0 < volLine f r t) :
    HasDerivAt (heatLine f hh r c) (heatSlope f h r c t) t := by
  have hv : HasDerivAt (volLine f r) (r*f.ρ⁻¹) t := affine_rate _ _ _
  have hp := ((ad_deriv f h r c t ht).div_const (f.g.γ-1)).add_const f.g.pInf
  apply ((hp.mul hv).add_const f.g.q).congr_deriv
  unfold heatSlope
  have he := sub_pos.mpr f.g.exponent
  generalize c*h/f.g.cv = z
  generalize r*f.ρ⁻¹ = v
  field_simp
  ring

theorem vol_near (r : ℝ) : ∀ᶠ t in 𝓝 0, 0 < volLine f r t := by
  have hv : HasDerivAt (volLine f r) (r*f.ρ⁻¹) 0 := affine_rate _ _ _
  exact hv.continuousAt.eventually (eventually_gt_nhds
    (by simpa [volLine] using inv_pos.mpr f.density : 0 < volLine f r 0))

theorem heat_second (r c : ℝ) :
    HasDerivAt (deriv (heatLine f hh r c))
      (f.P * f.ρ⁻¹ * r^2 + thermalSquare f h r c) 0 := by
  have hv : HasDerivAt (volLine f r) (r*f.ρ⁻¹) 0 := affine_rate _ _ _
  have hv0 : volLine f r 0 = f.ρ⁻¹ := by simp [volLine]
  have hp0 : adLine f h r c 0 = f.P := by simp [adLine,hv0,resolve f hh]
  have ht : 0 < volLine f r 0 := hv0.symm ▸ inv_pos.mpr f.density
  have hp := ad_deriv f h r c 0 ht
  have hs : HasDerivAt (heatSlope f h r c)
      (f.P * f.ρ⁻¹ * r^2 + thermalSquare f h r c) 0 := by
    apply (((hp.const_sub f.g.pInf).mul_const (r*f.ρ⁻¹)).add
      (((hp.mul hv).div_const (f.g.γ-1)).mul_const (c*h/f.g.cv))).congr_deriv
    rw [hp0,hv0,mul_div_cancel_right₀ _ (inv_ne_zero f.density.ne')]
    unfold thermalSquare
    have he := sub_pos.mpr f.g.exponent
    generalize c*h/f.g.cv = z
    generalize f.ρ⁻¹ = v
    field_simp
    ring
  exact hs.congr_of_eventuallyEq ((vol_near f r).mono fun t ht' => (heat_deriv f hh r c t ht').deriv)

theorem rank_split (k G : ℝ) {J : ℝ} (hJ : 0 < J) (a b : Vec) (c : ℝ) :
    rankLine f hh k J G a b c = fun t =>
      reinforced k (variation (tilt J G) a b t) +
      heatLine f hh (jacRate (tilt J G) a b / J) c t := by
  funext t
  simp only [rankLine,heatLine,volLine,affine_jacobian,tilt_jac]
  have he (L : ℝ) : (J + t*L) / (f.ρ*J) = f.ρ⁻¹ + t * (L / J * f.ρ⁻¹) := by
    rw [mul_comm f.ρ,←div_div,add_div,div_self hJ.ne',mul_div_assoc,div_eq_mul_inv _ f.ρ]
    ring
  rw [he]

theorem rank_second (k G : ℝ) {J : ℝ} (hJ : 0 < J) (a b : Vec) (c : ℝ) :
    let L := jacRate (tilt J G) a b
    HasDerivAt (deriv (rankLine f hh k J G a b c))
      (fiberForm k J G a b + volumeModulus f J * L^2 + thermalSquare f h (L/J) c) 0 := by
  let L := jacRate (tilt J G) a b
  rw [rank_split f hh k G hJ a b c]
  have hs := (reinforced_second k J G a b).add (heat_second f hh (L/J) c)
  have he : fiberForm k J G a b + (f.P * f.ρ⁻¹ * (L/J)^2 + thermalSquare f h (L/J) c) =
      fiberForm k J G a b + volumeModulus f J * L^2 + thermalSquare f h (L/J) c := by
    rw [volumeModulus,div_pow]
    ring
  rw [he] at hs
  apply hs.congr_of_eventuallyEq
  filter_upwards [vol_near f (L/J)] with t ht
  exact deriv_add (line_deriv (reinforced_potential k) (tilt J G) a b t).differentiableAt
    (heat_deriv f hh (L/J) c t ht).differentiableAt

theorem rank_strong {k J G : ℝ} (hk : 0 < k) (hJ : 0 < J) (hu : J ≤ 1)
    (hg : 5*|G| < J^2) (hv : 5*k*|G| < volumeModulus f J)
    {a b : Vec} {c : ℝ} (hne : (a ≠ 0 ∧ b ≠ 0) ∨ c ≠ 0) :
    0 < deriv (deriv (rankLine f hh k J G a b c)) 0 := by
  have hpos : 0 < volumeModulus f J := lt_of_le_of_lt (by positivity) hv
  have hsmall : |G| ≤ 1/2 := by nlinarith only [hg,hJ,hu]
  have hm : 0 < margin k (volumeModulus f J) J G := by
    rw [margin,sub_pos,lt_div_iff₀ (by norm_num : (0:ℝ) < 5),lt_min_iff]
    constructor
    · linarith only [mul_lt_mul_of_pos_left hg hk]
    · linarith only [hv]
  have ht := div_pos (mul_pos f.P_pos (inv_pos.mpr f.density)) (sub_pos.mpr f.g.exponent)
  rw [(rank_second f hh k G hJ a b c).deriv]
  have hl := coercive hk hpos hJ hu hsmall a b
  by_cases hab : a ≠ 0 ∧ b ≠ 0
  · have hp := mul_pos hm (mul_pos (norm_sq_positive hab.1) (norm_sq_positive hab.2))
    exact add_pos_of_pos_of_nonneg (hp.trans_le hl) (mul_nonneg ht.le (sq_nonneg _))
  have hc := hne.resolve_left hab
  push_neg at hab
  have hz : jacRate (tilt J G) a b = 0 := by
    by_cases ha : a = 0
    · simp [ha,jacRate,outer,contract]
    simp [hab ha,jacRate,outer,contract]
  have ha : 0 ≤ dot a a := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hb : 0 ≤ dot b b := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  apply add_pos_of_nonneg_of_pos ((mul_nonneg hm.le (mul_nonneg ha hb)).trans hl)
  rw [thermalSquare,hz,zero_div,mul_zero,sub_zero]
  exact mul_pos ht (sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero hc hh.ne') f.g.capacity.ne'))

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.ad_deriv
#print axioms Kasumi.Impact.Atlas.Rail.heat_deriv
#print axioms Kasumi.Impact.Atlas.Rail.vol_near
#print axioms Kasumi.Impact.Atlas.Rail.heat_second
#print axioms Kasumi.Impact.Atlas.Rail.rank_split
#print axioms Kasumi.Impact.Atlas.Rail.rank_second
#print axioms Kasumi.Impact.Atlas.Rail.rank_strong
