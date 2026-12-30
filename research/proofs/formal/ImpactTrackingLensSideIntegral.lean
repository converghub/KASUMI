import ImpactTrackingLensColumn

/-! Time and height integration of the transverse shear after cancellation of the two opposite drifts. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (g : Lens) (j : Bool)
variable {T L a b : ℝ}


def shearField (r : Rig) (p : ℝ × ℝ) := r.d.α * (p.2^2/2 + r.d.ν * p.1)
def sideField (r : Rig) :=
  {p : ℝ × ℝ | 0 < p.2}.indicator (shearField r) +
    {p : ℝ × ℝ | 1 < p.2}.indicator (fun _ => r.d.V)

def sideFactor (r : Rig) (T : ℝ) :=
  r.d.α * (4*T/3 + r.d.ν*T^2) + r.d.V*T

theorem side_lower (p : ℝ × ℝ) (hy : p.2 ≤ 0) : sideField r p = 0 := by
  simp [sideField,indicator_apply,not_lt.mpr hy,not_lt.mpr (hy.trans zero_le_one)]

theorem side_upper (p : ℝ × ℝ) (hy : 0 < p.2) :
    sideField r p = shearField r p + if p.2 ≤ 1 then 0 else r.d.V := by
  by_cases ht : p.2 ≤ 1 <;> simp [sideField,indicator_apply,not_le.mpr hy,ht,←not_le]

theorem side_height (t : ℝ) :
    (∫ y in Ioo (0:ℝ) 2, shearField r (t,y)) = r.d.α*(4/3 + r.d.ν * (2*t)) := by
  let F := fun y : ℝ => r.d.α * (y^3/6 + r.d.ν*t*y)
  have hd (y : ℝ) : HasDerivAt F (shearField r (t,y)) y := by
    apply (((((hasDerivAt_id' y).pow 3).div_const 6).add
      ((hasDerivAt_id' y).const_mul (r.d.ν*t))).const_mul r.d.α).congr_deriv
    unfold shearField
    dsimp only
    ring
  have hc : Continuous (fun y : ℝ => shearField r (t,y)) := by unfold shearField; fun_prop
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hc.intervalIntegrable _ _)]
  unfold F
  ring

theorem side_time (hT : 0 < T) :
    (∫ t in Ioo 0 T, r.d.α*(4/3 + r.d.ν * (2*t))) = r.d.α*(4*T/3 + r.d.ν*T^2) := by
  let F := fun t : ℝ => r.d.α*(4*t/3 + r.d.ν*t^2)
  have hd (t : ℝ) : HasDerivAt F (r.d.α*(4/3 + r.d.ν * (2*t))) t := by
    apply (((((hasDerivAt_id' t).const_mul 4).div_const 3).add
      (((hasDerivAt_id' t).pow 2).const_mul r.d.ν)).const_mul r.d.α).congr_deriv
    simp
  have hc : Continuous (fun t : ℝ => r.d.α*(4/3 + r.d.ν * (2*t))) := by fun_prop
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  simp [F]

theorem side_integral (hT : 0 < T) :
    (∫ p in Ioo 0 T ×ˢ Ioo (-2-c.R) 2, sideField r p ∂(volume.prod volume)) =
      sideFactor r T := by
  have hi (u : ℝ) (F : ℝ × ℝ → ℝ) (hc : Continuous F) :
      IntegrableOn F (Ioo 0 T ×ˢ Ioo u 2) (volume.prod volume) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hm (u : ℝ) : MeasurableSet {p : ℝ × ℝ | u < p.2} :=
    (isOpen_lt continuous_const continuous_snd).measurableSet
  have he (u : ℝ) (h : -2-c.R ≤ u) :
      (Ioo 0 T ×ˢ Ioo (-2-c.R) 2) ∩ {p : ℝ × ℝ | u < p.2} = Ioo 0 T ×ˢ Ioo u 2 := by
    ext p
    simp only [mem_inter_iff,mem_prod,mem_Ioo,mem_setOf_eq]
    constructor
    · rintro ⟨⟨ht,_,hy⟩,hu⟩
      exact ⟨ht,hu,hy⟩
    rintro ⟨ht,hu,hy⟩
    exact ⟨⟨ht,h.trans_lt hu,hy⟩,hu⟩
  have hc : Continuous (shearField r) := by unfold shearField; fun_prop
  rw [sideField,integral_add' ((hi _ _ hc).indicator (hm 0))
    ((hi _ _ continuous_const).indicator (hm 1)),setIntegral_indicator (hm 0),
    setIntegral_indicator (hm 1),he 0 (by linarith [c.radius]),he 1 (by linarith [c.radius]),
    setIntegral_prod _ (hi _ _ hc),setIntegral_prod _ (hi _ _ continuous_const)]
  simp only [side_height,side_time _ hT,setIntegral_const,smul_eq_mul,Real.volume_real_Ioo]
  rw [sideFactor]
  simp [max_eq_left hT.le]
  ring

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.side_lower
#print axioms Kasumi.Impact.Atlas.TrackingLens.side_upper
#print axioms Kasumi.Impact.Atlas.TrackingLens.side_height
#print axioms Kasumi.Impact.Atlas.TrackingLens.side_time
#print axioms Kasumi.Impact.Atlas.TrackingLens.side_integral
