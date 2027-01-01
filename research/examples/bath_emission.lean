import bath_piston

/-! Uniform comparisons between distinct admissible release branches.
At most half of each observed interval lies after gas impact. -/
noncomputable section
namespace Kasumi.Bath
open Set Kasumi.Release Kasumi.Transmission

theorem direct_ceiling {z : ℝ} (hz : z ∈ Icc 0.978 0.982) :
    S x z * loss solid (P x) (P z) ≤ 0.031 := by
  rw [release_formula start_stretch (post hz).1]
  have hs := (direct_enclosure hz).2
  have hx := start_stretch.1
  have hz' := (post hz).1.1
  have hv := hz.2
  have hl := hz.1
  have h₀ : 0 < z-x := by linarith only [hl,show x = 0.68 from rfl]
  have hr : 0 ≤ x+z-1/(2*x^2*z^2) := by
    apply le_trans (show (0:ℝ) ≤ x+0.978-1/(2*x^2*0.978^2) by norm_num [x])
    gcongr
  calc
    _ ≤ 2.016*((0.982-x)^3*(x+0.982-1/(2*x^2*0.982^2))) := by gcongr; norm_num [x]
    _ ≤ _ := by norm_num [x]

theorem emission_ceiling (d : Branch) : emitted d ≤ 0.033 := by
  have hw := (water_output d).2
  unfold emitted contactP
  unfold contactP at hw
  rcases d.property with hd | hd
  · have he : loss solid (P x) (P x) = 0 := by simp [loss]
    rw [hd,he,mul_zero]
    linarith only [hw,direct_ceiling (bracket d)]
  · linarith only [hw,leading_output hd,trailing_output hd (bracket d)]

theorem impact_correction (d : Branch) {t : ℝ} (ht : t ∈ slab) :
    shockInput d t - t * emitted d ∈ Icc (-0.00064*t) (0.00128*t) := by
  have he : heatRate (pattern d edge) = (back d).heat + heatRate (solidWaves d) := by
    simp [pattern,solidWaves,heatRate,surface,contact]
  have h : shockInput d t - t * emitted d =
      max 0 (t-hit d)*(heatRate (gasWaves d edge) - (back d).heat) := by
    rw [shockInput,← mechanical_rate d edge,he]
    rcases le_total t (hit d) with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
      ring
  rw [h]
  have hw : (back d).heat ∈ Ioc 0 0.00128 := water_output d
  obtain ⟨hl,hr⟩ := gas_output d
  have ha : max 0 (t-hit d) ≤ t/2 := max_le (div_nonneg ht.1 (by norm_num))
    (by linarith only [ht.2,(arrival d).1.1])
  have hp := le_max_left (0:ℝ) (t-hit d)
  constructor
  · linarith only [ha,mul_le_mul_of_nonneg_left
      (show -0.00128 ≤ heatRate (gasWaves d edge) - (back d).heat by
        linarith only [hl,hw.2]) hp]
  · linarith only [ha,mul_le_mul_of_nonneg_left
      (show heatRate (gasWaves d edge) - (back d).heat ≤ 0.00256 by
        linarith only [hr,hw.1]) hp]

theorem input_ceiling (d : Branch) {t : ℝ} (ht : t ∈ slab) : shockInput d t ≤ 0.035*t := by
  linarith only [ht.1,(impact_correction d ht).2,
    mul_le_mul_of_nonneg_left (emission_ceiling d) ht.1]

theorem input_advantage {y t : ℝ} (hy : y ∈ Icc 0.6 0.601) (ht : t ∈ slab) :
    0.006*t ≤ shockInput Release.direct t - shockInput (split y hy) t := by
  linarith only [ht.1,(impact_correction Release.direct ht).1,(impact_correction (split y hy) ht).2,
    mul_le_mul_of_nonneg_left (emission_drop hy).le ht.1]

theorem mixing_range (d : Branch) : mix d ∈ Icc (0.544196:ℝ) 0.544221 := by
  obtain ⟨hl,hr⟩ := endpoints_order d
  have hi : root d < 0.9802628 :=
    ((root_strict.monotone hr).trans direct_decimal.2).trans_lt (by norm_num)
  have lo : 0.9802508 < root d :=
    lt_of_lt_of_le (by norm_num) (first_decimal.1.trans (root_strict.monotone hl))
  have h : root d ∈ Ici 0.6 := by
    apply mem_Ici.mpr
    linarith only [lo]
  have hd : 1.193928 < contactP d :=
    lt_trans (by norm_num [P]) (P_anti h (by norm_num) hi)
  have hu : contactP d < 1.194045 :=
    lt_trans (P_anti (by norm_num) h lo) (by norm_num [P])
  have hp : 0 < 1 + contactP d := by linarith only [hd]
  exact ⟨(le_div_iff₀ hp).mpr (by linarith only [hd]),
    (div_le_iff₀ hp).mpr (by linarith only [hu])⟩

theorem mixing_close (d e : Branch) : |mix d - mix e| ≤ 0.00003 := by
  obtain ⟨dl,dr⟩ := mixing_range d
  obtain ⟨el,er⟩ := mixing_range e
  exact abs_le.mpr ⟨by linarith only [dl,er],by linarith only [dr,el]⟩

end Kasumi.Bath
end
#print axioms Kasumi.Bath.direct_ceiling
#print axioms Kasumi.Bath.emission_ceiling
#print axioms Kasumi.Bath.impact_correction
#print axioms Kasumi.Bath.input_ceiling
#print axioms Kasumi.Bath.input_advantage
#print axioms Kasumi.Bath.mixing_range
#print axioms Kasumi.Bath.mixing_close
