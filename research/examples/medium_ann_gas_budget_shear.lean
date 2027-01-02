import medium_ann_gas_budget

/-! Total energy in the moving gas shell, per radian and unit axial length.
The shear label absorbs the radial volume weight, including its time dependence. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Wave Set Filter
open Driven (ratio slip ratio_gt tailK tailK_pos front stream_values content xCurrent preShock)
open scoped Topology

variable {a b M t : ℝ} {R V : ℝ → ℝ} {F : ℝ × ℝ → ℝ}

def shearEnergy (F : Profile) (θ p : ℝ) := (∫ r in (0:ℝ)..p, (F (r,θ))^2)/12

theorem shear_rate (hF : Continuous F) (θ p : ℝ) :
    HasDerivAt (shearEnergy F θ) ((F (p,θ))^2/12) p := by
  have hc : Continuous (fun r => (F (r,θ))^2) := by fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 p)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).div_const 12

def transverse (R V : ℝ → ℝ) (F : Profile) (t θ x : ℝ) :=
  t^4*x*R x*(F (t^6*x*R x*(V x-2*x),θ))^2/2

theorem shear_storage {θ : ℝ} (hM : 1 < M) (hab : a < b)
    (hl : ∀ x ∈ Icc a b, Layer (tailK M) R V x)
    (hr : R a = ratio M) (ha : V a = slip M + 2*a) (hb : V b = 2*b)
    (hF : Continuous F) (hij : IntervalIntegrable (transverse R V F t θ) MeasureTheory.volume a b) :
    t^2*(∫ x in a..b, transverse R V F t θ x) = shearEnergy F θ (t^6*a*M) := by
  let p := fun x => t^6*x*R x*(V x-2*x)
  have hd (x) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun s => -shearEnergy F θ (p s)) (t^2*transverse R V F t θ x) x := by
    rw [uIcc_of_le hab.le] at hx
    obtain ⟨hx',_,r,v,hR,hV,hm,_⟩ := hl x hx
    have hw : x*((V x-2*x)*r + R x*v) = -2*x*R x - R x*V x := by
      rw [hm]
      field_simp
      ring
    have dp : HasDerivAt p (-6*t^6*x*R x) x := by
      refine ((((hasDerivAt_id' x).const_mul (t^6)).mul hR).mul
        (hV.sub ((hasDerivAt_id' x).const_mul 2))).congr_deriv ?_
      dsimp
      linear_combination t^6 * hw
    refine ((shear_rate hF θ (p x)).comp x dp).neg.congr_deriv ?_
    unfold transverse p
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hij.const_mul (t^2))
  have h1 : p a = t^6*a*M := by
    have h := one_pos.trans (ratio_gt hM)
    unfold p
    rw [hr,ha,add_sub_cancel_right,slip]
    field_simp
    ring
  have h2 : p b = 0 := by simp [p,hb]
  have hz : shearEnergy F θ 0 = 0 := by simp [shearEnergy]
  rw [intervalIntegral.integral_const_mul,h1,h2,hz] at he
  simpa using he

theorem moving_storage (hM : 1 < M) (hab : a < b)
    (hl : ∀ x ∈ Icc a b, Layer (tailK M) R V x)
    (hz : ∀ x ∈ Icc a b, (V x-2*x)^2 < tailK M * R x)
    (hr : R a = ratio M) (ha : V a = slip M + 2*a) (hb : V b = 2*b)
    (hF : Continuous F) (ht : 0 < t) (θ z : ℝ) :
    (∫ x in (a*t^2)..(b*t^2), x * amount .energy (tube (tailK M) R V F t x θ z)) =
      t^8*(∫ x in a..b, x*(R x*(V x)^2/2 + tailK M*(R x)^2/2)) +
        shearEnergy F θ (t^6*a*M) := by
  obtain ⟨cr,cv,_⟩ := layer_continuity hl hz
  have hp : ContinuousOn (fun x => t^6*(x*(R x*(V x)^2/2 + tailK M*(R x)^2/2)))
      (Icc a b) := by fun_prop
  have hs : ContinuousOn (transverse R V F t θ) (Icc a b) := by
    unfold transverse
    fun_prop
  have hi := hs.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le
  have hg (x) (hx : x ∈ uIcc a b) :
      (x*t^2) * amount .energy (tube (tailK M) R V F t (x*t^2) θ z) =
      t^6*(x*(R x*(V x)^2/2 + tailK M*(R x)^2/2)) + transverse R V F t θ x := by
    rw [uIcc_of_le hab.le] at hx
    simp only [tube,mul_div_cancel_right₀ _ (pow_ne_zero 2 ht.ne')]
    rw [(stream_values ht (hl x hx).2.1 (tailK_pos hM) _ _ .energy).1]
    unfold transverse content
    ring
  rw [← intervalIntegral.smul_integral_comp_mul_right,smul_eq_mul,
    intervalIntegral.integral_congr hg,intervalIntegral.integral_add
      (hp.intervalIntegrable_of_Icc hab.le) hi,intervalIntegral.integral_const_mul,mul_add,
      shear_storage hM hab hl hr ha hb hF hi]
  ring

theorem moving_energy (hM : 1 < M) (hab : front M < b)
    (hl : ∀ x ∈ Icc (front M) b, Layer (tailK M) R V x)
    (hz : ∀ x ∈ Icc (front M) b, (V x-2*x)^2 < tailK M * R x)
    (hr : R (front M) = ratio M) (ha : V (front M) = slip M + 2*front M) (hb : V b = 2*b)
    (hg : GasBudget M b R V) (hF : Continuous F) (ht : 0 < t) (θ z : ℝ) :
    HasDerivAt (fun s => ∫ x in (front M*s^2)..(b*s^2), x * amount .energy (tube (tailK M) R V F s x θ z))
      (front M*t^2*movingFlux .energy (2*front M*t) (preShock M (front M) t (F (t^6*front M*M,θ))) -
      2*b^2*t^3*(t^4*(tailK M*(R b)^2/2))) t := by
  have h := ((hasDerivAt_id' t).pow 8).mul_const
    (∫ x in (front M)..b, x*(R x*(V x)^2/2 + tailK M*(R x)^2/2))
  have hs := (shear_rate hF θ (t^6*front M*M)).comp t
    ((((hasDerivAt_id' t).pow 6).mul_const (front M)).mul_const M)
  refine ((h.add hs).congr_deriv ?_).congr_of_eventuallyEq ?_
  · unfold movingFlux preShock
    obtain ⟨he,hq,_⟩ := stream_values ht one_pos one_pos (M+2*front M) (F (t^6*front M*M,θ)) .energy
    rw [he,hq]
    simp only [xCurrent,content]
    norm_num
    linear_combination t^7 * hg.total
  · filter_upwards [lt_mem_nhds ht] with s hs using moving_storage hM hab hl hz hr ha hb hF hs θ z

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.shear_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.shear_storage
#print axioms Kasumi.FreeBoundary.Medium.Annulus.moving_storage
#print axioms Kasumi.FreeBoundary.Medium.Annulus.moving_energy
