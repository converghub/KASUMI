import bath_heat
import release_shear

/-! The reflected fan does not reach the water–solid contact during
the experiment. Integrating its stretch through the fan gives the
velocity increment that connects the gas-side trace to the solid. -/
noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory Kasumi.Release Kasumi.Transmission

theorem fan_at_contact (d : Branch) {s : ℝ} (hs : s ∈ Icc 0 (1-hit d)) :
    expansion d s 0 - expansion d 0 0 = (hi d-lo d)*(Real.sqrt 2*s) := by
  have ht := (lo_spec d).1.2.le
  have hint (τ : ℝ) : IntervalIntegrable
      (fun r => -2/r^3 * ramp 0 (edge+soundRay r*τ)) volume (lo d) (hi d) := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht
    intro r hr
    have hp : 0 < r := (zero_lt_one.trans (lo_spec d).1.1).trans_le hr.1
    apply ContinuousAt.continuousWithinAt
    unfold soundRay ramp
    fun_prop (disch := positivity)
  have he : (∫ _ in lo d..hi d, Real.sqrt 2*s) = (hi d-lo d)*(Real.sqrt 2*s) := by
    rw [intervalIntegral.integral_const,smul_eq_mul]
  rw [expansion,expansion,← intervalIntegral.integral_sub (hint s) (hint 0),← he]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro r hr
  have hm := speeds_match ⟨1,0,0⟩ 0 ((zero_lt_one.trans (lo_spec d).1.1).trans_le hr.1)
  simp only [fluxSlope,densitySlope,zero_mul,add_zero,neg_mul,one_mul] at hm
  dsimp only
  rw [ramp_on ((transmitted_order d hs).2.1 r hr).2.le,mul_zero,add_zero,
    ramp_on (show edge ≤ 0 by norm_num [edge])]
  linear_combination s * hm

theorem gas_at_contact (d : Branch) {s : ℝ} (hs : 0 ≤ s) :
    place gasState (gasWaves d edge) s 0 - place gasState (gasWaves d edge) 0 0 =
      surfaceU d * s := by
  have hp : 1 < (lo d)^4 := one_lt_pow₀ (lo_spec d).1.1 (by norm_num)
  obtain ⟨hv,hv',_⟩ := rankine_hugoniot air le_rfl hp
  rw [J_base] at hv'
  have he : edge ≤ 0 := by norm_num [edge]
  have ht := (add_le_of_nonpos_right (a := edge)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv.le) hs)).trans he
  simp only [place,gasState,gasWaves,gasShock,gasContact,reflected,contact,weighted,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,stretch,J_base,point,
    zero_mul,add_zero,ramp_on ht,ramp_on he,mul_zero,surfaceU]
  linear_combination -s * hv'

theorem contact_trace (d : Branch) {t : ℝ} (ht : t ∈ slab) :
    trajectory d t 0 = contactU d * t := by
  unfold trajectory
  split
  · next h => exact contact_position d ⟨ht.1,h⟩
  · next h =>
    have hs : t-hit d ∈ Icc 0 (1-hit d) := ⟨by linarith,sub_le_sub_right ht.2 _⟩
    have hz : (0:ℝ) ∈ Icc 0 (1-hit d) :=
      ⟨le_rfl,by linarith only [(arrival d).1.2]⟩
    have h₀ : newPlace d 0 0 = contactU d * hit d := by
      rw [reconnect]
      exact contact_position d ⟨by linarith only [(arrival d).1.1],le_rfl⟩
    have hm := (lo_spec d).2
    unfold matchGas rhs at hm
    have hg := gas_at_contact d hs.1
    unfold surfaceU at hg
    have hf := fan_at_contact d hs
    unfold expansion at hf
    rw [newPlace,zero_width (transmitted_order d hs).2.2 le_rfl]
    rw [newPlace,zero_width (transmitted_order d hz).2.2 le_rfl] at h₀
    linear_combination hg + hf + h₀ - (t-hit d)*hm

end Kasumi.Bath
end
#print axioms Kasumi.Bath.fan_at_contact
#print axioms Kasumi.Bath.gas_at_contact
#print axioms Kasumi.Bath.contact_trace
