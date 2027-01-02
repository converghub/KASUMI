import medium_acc_power
import medium_acc_jump
import medium_acc_bulk_trace

/-! The label derivative removes the tangential kinetic energy from
the six-power similarity law. The resulting moving-interval identity
holds at every transverse location, including for nonuniform shear. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Wave Set Filter
open scoped Topology

variable {a b M t : ℝ} {R V : ℝ → ℝ} {F : ℝ × ℝ → ℝ}

def shearEnergy (F : Profile) (z p : ℝ) := (∫ r in (0:ℝ)..p, (F (r,z))^2)/8

theorem shear_rate (hF : Continuous F) (z p : ℝ) :
    HasDerivAt (shearEnergy F z) ((F (p,z))^2/8) p := by
  have hc : Continuous (fun r => (F (r,z))^2) := by fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 p)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).div_const 8

def transverse (R V : ℝ → ℝ) (F : Profile) (t z x : ℝ) :=
  t^2*R x*(F (t^4*R x*(V x-2*x),z))^2/2

theorem shear_storage {z : ℝ} (hM : 1 < M) (hab : a < b)
    (hl : ∀ x ∈ Icc a b, LayerAt (tailK M) R V x)
    (hr : R a = ratio M) (ha : V a = slip M + 2*a) (hb : V b = 2*b)
    (hF : Continuous F) (hij : IntervalIntegrable (transverse R V F t z) MeasureTheory.volume a b) :
    t^2*(∫ x in a..b, transverse R V F t z x) = shearEnergy F z (t^4*M) := by
  let p := fun x => t^4*R x*(V x-2*x)
  have hd (x) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun s => -shearEnergy F z (p s)) (t^2*transverse R V F t z x) x := by
    rw [uIcc_of_le hab.le] at hx
    obtain ⟨_,r,v,hR,hV,hm,_⟩ := hl x hx
    have dp : HasDerivAt p (-4*t^4*R x) x := by
      refine ((hR.const_mul (t^4)).mul (hV.sub ((hasDerivAt_id' x).const_mul 2))).congr_deriv ?_
      dsimp
      linear_combination t^4 * hm
    refine ((shear_rate hF z (p x)).comp x dp).neg.congr_deriv ?_
    unfold transverse p
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hij.const_mul (t^2))
  have h1 : p a = t^4*M := by
    have h := one_pos.trans (ratio_gt hM)
    unfold p
    rw [hr,ha,add_sub_cancel_right,slip]
    field_simp
    ring
  have h2 : p b = 0 := by simp [p,hb]
  have hz : shearEnergy F z 0 = 0 := by simp [shearEnergy]
  rw [intervalIntegral.integral_const_mul,h1,h2,hz] at he
  simpa using he

theorem moving_storage (hM : 1 < M) (hab : a < b)
    (hl : ∀ x ∈ Icc a b, LayerAt (tailK M) R V x)
    (hz : ∀ x ∈ Icc a b, (V x-2*x)^2 < tailK M * R x)
    (hr : R a = ratio M) (ha : V a = slip M + 2*a) (hb : V b = 2*b)
    (hF : Continuous F) (ht : 0 < t) (y z : ℝ) :
    (∫ x in (a*t^2)..(b*t^2), amount .energy (stream (tailK M) R V F t x y z)) =
      t^6*(∫ x in a..b, R x*(V x)^2/2 + tailK M*(R x)^2/2) +
        shearEnergy F z (t^4*M) := by
  obtain ⟨cr,cv,_⟩ := layer_continuity hl hz
  have hp : ContinuousOn (fun x => t^4*(R x*(V x)^2/2 + tailK M*(R x)^2/2))
      (Icc a b) := by fun_prop
  have hs : ContinuousOn (transverse R V F t z) (Icc a b) := by
    unfold transverse
    fun_prop
  have hi := hs.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le
  have hg (x) (hx : x ∈ uIcc a b) :
      amount .energy (stream (tailK M) R V F t (x*t^2) y z) =
      t^4*(R x*(V x)^2/2 + tailK M*(R x)^2/2) + transverse R V F t z x := by
    rw [uIcc_of_le hab.le] at hx
    simp only [stream,mul_div_cancel_right₀ _ (pow_ne_zero 2 ht.ne')]
    rw [(stream_values ht (hl x hx).1 (tailK_pos hM) _ _ .energy).1]
    unfold transverse content
    ring
  rw [← intervalIntegral.smul_integral_comp_mul_right,smul_eq_mul,
    intervalIntegral.integral_congr hg,intervalIntegral.integral_add
      (hp.intervalIntegrable_of_Icc hab.le) hi,intervalIntegral.integral_const_mul,mul_add,
      shear_storage hM hab hl hr ha hb hF hi]
  ring

theorem moving_energy (hM : 1 < M) (hab : a < b)
    (hl : ∀ x ∈ Icc a b, LayerAt (tailK M) R V x)
    (hz : ∀ x ∈ Icc a b, (V x-2*x)^2 < tailK M * R x)
    (hr : R a = ratio M) (ha : V a = slip M + 2*a) (hb : V b = 2*b)
    (hg : GasBudget M a b R V) (hF : Continuous F) (ht : 0 < t) (y z : ℝ) :
    HasDerivAt (fun s => ∫ x in (a*s^2)..(b*s^2), amount .energy (stream (tailK M) R V F s x y z))
      (movingFlux .energy (2*a*t) (preShock M a t (F (t^4*M,z))) -
      2*b*t*(t^4*(tailK M*(R b)^2/2))) t := by
  have h := ((hasDerivAt_id' t).pow 6).mul_const
    (∫ x in a..b, R x*(V x)^2/2 + tailK M*(R x)^2/2)
  have hs := (shear_rate hF z (t^4*M)).comp t (((hasDerivAt_id' t).pow 4).mul_const M)
  refine ((h.add hs).congr_deriv ?_).congr_of_eventuallyEq ?_
  · unfold movingFlux preShock
    obtain ⟨he,hq,_⟩ := stream_values ht one_pos one_pos (M+2*a) (F (t^4*M,z)) .energy
    rw [he,hq]
    simp only [xCurrent,content]
    norm_num
    linear_combination t^5 * hg.total
  · filter_upwards [lt_mem_nhds ht] with s hs using moving_storage hM hab hl hz hr ha hb hF hs y z

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.shear_rate
#print axioms Kasumi.FreeBoundary.Medium.Driven.shear_storage
#print axioms Kasumi.FreeBoundary.Medium.Driven.moving_storage
#print axioms Kasumi.FreeBoundary.Medium.Driven.moving_energy
