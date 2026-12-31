import ImpactRailHeat
import ImpactEnvelopePlane
import ImpactEnvelopeSlope

/-! On the positive specific-volume half-plane the thermal energy has a
positive directional Hessian even at negative physical pressure. The
gradient constraint holds precisely at positive physical pressure. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Kasumi.Impact.Envelope Filter Set Real
open scoped Topology
open StiffPhase (EOS)

def chart (g : EOS) (x : Plane) :=
  (thermalEOS g (show (0 : ℝ) < 1 by norm_num)).U (x 0) (x 1)

def thermalStation (a : Fluid) := pair a.ρ⁻¹ (entropy a 1)

def chartAdiabat (g : EOS) (x : Plane) := adiabat g 1 (x 1) (x 0)

def chartSlope (g : EOS) (x v : Plane) :=
  (g.pInf - chartAdiabat g x) * v 0 +
    chartAdiabat g x * x 0 / (g.γ - 1) * (v 1 / g.cv)

theorem chart_coord_smooth (i : Fin 2) (x : Plane) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Plane => y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt

theorem chart_coord_deriv (i : Fin 2) (x v : Plane) (t : ℝ) :
    HasDerivAt (fun s => line x v s i) (v i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (line_deriv x v t)

theorem chart_adiabat_smooth (g : EOS) (x : Plane) (hx : 0 < x 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (chartAdiabat g) x :=
  ((((chart_coord_smooth 1 x).mul contDiffAt_const).div_const g.cv).sub
    (contDiffAt_const.mul ((chart_coord_smooth 0 x).log hx.ne'))).exp

theorem chart_smooth (g : EOS) (x : Plane) (hx : 0 < x 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (chart g) x :=
  ((((chart_adiabat_smooth g x hx).div_const (g.γ - 1)).add contDiffAt_const).mul
    (chart_coord_smooth 0 x)).add contDiffAt_const

theorem chart_adiabat_deriv (g : EOS) (x v : Plane) (t : ℝ) (ht : 0 < line x v t 0) :
    HasDerivAt (fun s => chartAdiabat g (line x v s))
      (chartAdiabat g (line x v t) * (v 1 / g.cv - g.γ * (v 0 / line x v t 0))) t := by
  have hv := chart_coord_deriv 0 x v t
  have hs := ((chart_coord_deriv 1 x v t).mul_const 1).div_const g.cv
  apply (hs.sub ((hv.log ht.ne').const_mul g.γ)).exp.congr_deriv
  rw [mul_one (v 1)]
  rfl

theorem chart_deriv (g : EOS) (x v : Plane) (t : ℝ) (ht : 0 < line x v t 0) :
    HasDerivAt (fun s => chart g (line x v s)) (chartSlope g (line x v t) v) t := by
  have hv := chart_coord_deriv 0 x v t
  have hp := ((chart_adiabat_deriv g x v t ht).div_const (g.γ - 1)).add_const g.pInf
  apply ((hp.mul hv).add_const g.q).congr_deriv
  unfold chartSlope
  have he := sub_pos.mpr g.exponent
  generalize v 1 / g.cv = z
  field_simp
  ring

theorem chart_second (g : EOS) (x v : Plane) (t : ℝ) (ht : 0 < line x v t 0) :
    HasDerivAt (deriv (fun s => chart g (line x v s)))
      (chartAdiabat g (line x v t) * line x v t 0 * (v 0 / line x v t 0)^2 +
       chartAdiabat g (line x v t) * line x v t 0 / (g.γ - 1) *
         (v 1 / g.cv - (g.γ - 1) * (v 0 / line x v t 0))^2) t := by
  have hv := chart_coord_deriv 0 x v t
  have hp := chart_adiabat_deriv g x v t ht
  have he : deriv (fun s => chart g (line x v s)) =ᶠ[𝓝 t]
      (fun s => chartSlope g (line x v s) v) := by
    filter_upwards [hv.continuousAt.eventually (eventually_gt_nhds ht)] with s hs
    exact (chart_deriv g x v s hs).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  apply (((hp.const_sub g.pInf).mul_const (v 0)).add
    (((hp.mul hv).div_const (g.γ - 1)).mul_const (v 1 / g.cv))).congr_deriv
  have hg := sub_pos.mpr g.exponent
  generalize v 1 / g.cv = z
  field_simp
  ring

theorem chart_strict (g : EOS) (x v : Plane) (t : ℝ) (ht : 0 < line x v t 0)
    (hv : v ≠ 0) : 0 < deriv (deriv (fun s => chart g (line x v s))) t := by
  rw [(chart_second g x v t ht).deriv]
  have hp : 0 < chartAdiabat g (line x v t) := exp_pos _
  have hu := mul_pos hp ht
  have he := div_pos hu (sub_pos.mpr g.exponent)
  by_cases h : v 0 = 0
  · have h₁ : v 1 ≠ 0 := by
      intro hz
      apply hv
      ext i
      fin_cases i
      · exact h
      · exact hz
    rw [h,zero_div,mul_zero,sub_zero]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hu.le (sq_nonneg _))
      (mul_pos he (sq_pos_of_ne_zero (div_ne_zero h₁ g.capacity.ne')))
  exact add_pos_of_pos_of_nonneg (mul_pos hu (sq_pos_of_ne_zero (div_ne_zero h ht.ne')))
    (mul_nonneg he.le (sq_nonneg _))

theorem chart_good (g : EOS) (x : Plane) (hx : 0 < x 0) : GoodAt univ (chart g) x := by
  refine ⟨chart_smooth g x hx,mem_univ _,fun y v t ht hv => ?_⟩
  exact chart_strict g y v t (ht.symm ▸ hx) hv

theorem chart_fderiv (g : EOS) (x : Plane) (hx : 0 < x 0) (v : Plane) :
    fderiv ℝ (chart g) x v = chartSlope g x v := by
  have h := chart_deriv g x v 0 (by rwa [line_zero])
  rw [line_zero] at h
  exact (variation (differentiable (chart_good g x hx)) v).unique h

theorem chart_cone_iff (g : EOS) (x : Plane) (hx : 0 < x 0) :
    fderiv ℝ (chart g) x ∈ cone ↔ g.pInf < chartAdiabat g x := by
  have hp : 0 < chartAdiabat g x := exp_pos _
  have hT := mul_pos (div_pos (mul_pos hp hx) (sub_pos.mpr g.exponent))
    (div_pos one_pos g.capacity)
  simp only [cone,mem_setOf_eq,chart_fderiv g x hx,chartSlope,fst,snd,zero_div,
    mul_zero,mul_one,zero_add,add_zero,sub_neg,hT,and_true]

theorem thermalStation_volume (a : Fluid) : 0 < thermalStation a 0 :=
  inv_pos.mpr a.density

theorem chart_station_energy (a : Fluid) : chart a.g (thermalStation a) = internal a :=
  energy a (show (0 : ℝ) < 1 by norm_num)

theorem chart_station_adiabat (a : Fluid) : chartAdiabat a.g (thermalStation a) = a.P :=
  resolve a (show (0 : ℝ) < 1 by norm_num)

theorem chart_station_gradient (a : Fluid) (v : Plane) :
    fderiv ℝ (chart a.g) (thermalStation a) v = -a.p * v 0 + temperature a * v 1 := by
  rw [chart_fderiv _ _ (thermalStation_volume a),chartSlope,chart_station_adiabat,
    thermalStation,fst,temperature,Fluid.P]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem chart_germ (a : Fluid) (hp : 0 < a.p) :
    Germ cone (chart a.g) (thermalStation a) := by
  have hv := thermalStation_volume a
  have hP : a.g.pInf < chartAdiabat a.g (thermalStation a) := by
    rw [chart_station_adiabat,Fluid.P]
    exact lt_add_of_pos_left _ hp
  filter_upwards [(chart_coord_smooth 0 _).continuousAt.eventually (eventually_gt_nhds hv),
    (chart_adiabat_smooth _ _ hv).continuousAt.eventually (eventually_gt_nhds hP)] with x hx h
  have H := chart_good a.g x hx
  exact ⟨H.smooth,(chart_cone_iff _ x hx).mpr h,H.positive⟩

theorem chart_germ_iff (a : Fluid) :
    Germ cone (chart a.g) (thermalStation a) ↔ 0 < a.p := by
  refine ⟨fun h => ?_,chart_germ a⟩
  have H := (chart_cone_iff _ _ (thermalStation_volume a)).mp
    (Filter.Eventually.self_of_nhds h).gradient
  rw [chart_station_adiabat,Fluid.P] at H
  exact pos_of_lt_add_left H

theorem chart_tangent (a : Fluid) (x : Plane) :
    tangent (chart a.g) (thermalStation a) x =
      internal a - a.p * (x 0 - a.ρ⁻¹) + temperature a * (x 1 - entropy a 1) := by
  rw [tangent,chart_station_energy,chart_station_gradient,PiLp.sub_apply,PiLp.sub_apply,
    thermalStation,fst,snd]
  ring

theorem chart_support (g : EOS) (x y : Plane) (hx : 0 < x 0) (hy : 0 < y 0)
    (hne : x ≠ y) : tangent (chart g) x y < chart g y := by
  have hc : Convex ℝ Envelope.positive :=
    (convex_Ioi (0 : ℝ)).linear_preimage (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2))
  exact strict_support hc (fun z hz => chart_good g z hz) hx hy hne

theorem chart_strict_support (a b : Fluid) (hg : a.g = b.g)
    (hne : thermalStation a ≠ thermalStation b) :
    tangent (chart a.g) (thermalStation a) (thermalStation b) < internal b := by
  have h := chart_support a.g _ _ (thermalStation_volume a) (thermalStation_volume b) hne
  exact h.trans_eq (by rw [hg,chart_station_energy])

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.chart_coord_smooth
#print axioms Kasumi.Impact.Atlas.Rail.chart_coord_deriv
#print axioms Kasumi.Impact.Atlas.Rail.chart_adiabat_smooth
#print axioms Kasumi.Impact.Atlas.Rail.chart_smooth
#print axioms Kasumi.Impact.Atlas.Rail.chart_adiabat_deriv
#print axioms Kasumi.Impact.Atlas.Rail.chart_deriv
#print axioms Kasumi.Impact.Atlas.Rail.chart_second
#print axioms Kasumi.Impact.Atlas.Rail.chart_strict
#print axioms Kasumi.Impact.Atlas.Rail.chart_good
#print axioms Kasumi.Impact.Atlas.Rail.chart_fderiv
#print axioms Kasumi.Impact.Atlas.Rail.chart_cone_iff
#print axioms Kasumi.Impact.Atlas.Rail.thermalStation_volume
#print axioms Kasumi.Impact.Atlas.Rail.chart_station_energy
#print axioms Kasumi.Impact.Atlas.Rail.chart_station_adiabat
#print axioms Kasumi.Impact.Atlas.Rail.chart_station_gradient
#print axioms Kasumi.Impact.Atlas.Rail.chart_germ
#print axioms Kasumi.Impact.Atlas.Rail.chart_germ_iff
#print axioms Kasumi.Impact.Atlas.Rail.chart_tangent
#print axioms Kasumi.Impact.Atlas.Rail.chart_support
#print axioms Kasumi.Impact.Atlas.Rail.chart_strict_support
