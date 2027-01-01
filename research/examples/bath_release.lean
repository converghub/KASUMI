import bath_memory
import bath_flux
import release_decision

/-! Longitudinal heat seen by the shear system. At impact the water
front is replaced by the gas front. The solid fronts keep moving. -/
noncomputable section
namespace Kasumi.Bath
open Set Kasumi.Transmission Kasumi.Release

def shockInput (b : Branch) (t : ℝ) :=
  min t (hit b) * heatRate (pattern b edge) +
  max 0 (t-hit b)*(heatRate (gasWaves b edge)+heatRate (solidWaves b))

theorem shockInput_cont (b : Branch) : Continuous (shockInput b) := by
  unfold shockInput
  fun_prop

theorem shockInput_components (b : Branch) (t : ℝ) :
    shockInput b t = heatRate (solidWaves b)*t + (back b).heat*min t (hit b) +
      (gasShock b edge).heat*max 0 (t-hit b) := by
  have hw : heatRate (pattern b edge) = (back b).heat + heatRate (solidWaves b) := by
    simp [pattern,solidWaves,heatRate,surface,contact]
  have hg : heatRate (gasWaves b edge) = (gasShock b edge).heat := by
    simp [heatRate,gasWaves,gasContact,contact]
  rw [shockInput,hw,hg]
  rcases le_total t (hit b) with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
    ring

theorem solid_output_pos (b : Branch) : 0 < heatRate (solidWaves b) := by
  have ht : 0 ≤ heatRate (tailWaves b) := by
    unfold tailWaves
    split
    · exact le_rfl
    · next h => simpa [heatRate] using (leading_ok b h).2.le
  simpa [solidWaves,heatRate,interface,contact] using add_pos_of_pos_of_nonneg (retreat_ok b).2 ht

theorem shockInput_strict (b : Branch) : StrictMono (shockInput b) := by
  intro s t h
  rw [shockInput_components,shockInput_components]
  exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h
    (solid_output_pos b)) (mul_le_mul_of_nonneg_left (min_le_min h.le le_rfl) (back_ok b).2.le))
    (mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right h.le _))
      (gas_valid b edge).2.1.le)

theorem shockInput_mono (b : Branch) : Monotone (shockInput b) := (shockInput_strict b).monotone

theorem shockInput_zero (b : Branch) : shockInput b 0 = 0 := by
  have h : 0 ≤ hit b := by linarith only [(arrival b).1.1]
  rw [shockInput,min_eq_left h,max_eq_left (sub_nonpos.mpr h)]
  ring

theorem shockInput_one (b : Branch) : shockInput b 1 = thinHeat b := by
  have h : hit b ≤ 1 := by linarith only [(arrival b).1.2]
  rw [shockInput,min_eq_right h,max_eq_right (sub_nonneg.mpr h),thinHeat]

theorem shockInput_pos (b : Branch) {t : ℝ} (ht : 0 < t) : 0 < shockInput b t :=
  (shockInput_zero b).symm.trans_lt (shockInput_strict b ht)

def pulse (x : ℝ) := 8*x^2*(1-x)^2
def packet : Profile := ![fun _ => 0, fun _ => 0, pulse, pulse, fun _ => 0, fun _ => 0]

theorem packet_values (x : ℝ) :
    packet 0 x = 0 ∧ packet 1 x = 0 ∧ packet 2 x = pulse x ∧ packet 3 x = pulse x ∧
    packet 4 x = 0 ∧ packet 5 x = 0 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem pulse_range (x : ℝ) (hx : x ∈ slab) : pulse x ∈ Icc (0:ℝ) (1/2) := by
  have h : 0 ≤ x*(1-x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have k : x*(1-x) ≤ 1/4 := by nlinarith only [sq_nonneg (x-1/2)]
  unfold pulse
  exact ⟨by positivity,by nlinarith only [pow_le_pow_left₀ h k 2]⟩

theorem packet_fits (b : ℝ) : Initial b packet := by
  constructor
  · intro i
    have hp : Continuous pulse := by unfold pulse; fun_prop
    fin_cases i <;> first | exact continuous_const | exact hp
  · intro i
    have ho (i : Idx) : packet i 1 = 0 := by
      fin_cases i <;> first | rfl | exact (show pulse 1 = 0 by norm_num [pulse])
    have hz (i : Idx) : packet i 0 = 0 := by
      fin_cases i <;> first | rfl | exact (show pulse 0 = 0 by norm_num [pulse])
    rw [hz]
    simp only [ho]
    fin_cases i <;> simp [scatter,turn]
  · intro i x hx
    have hp : |pulse x| ≤ 7/8 := by
      rw [abs_of_nonneg (pulse_range x hx).1]
      linarith only [(pulse_range x hx).2]
    fin_cases i <;> first | exact hp | exact (show |(0:ℝ)| ≤ 7/8 by norm_num)

theorem pulse_moments :
    (∫ x in (0:ℝ)..1, pulse x) = 4/15 ∧
    (∫ x in (0:ℝ)..1, (pulse x)^2/2) = 16/315 := by
  have hc : Continuous pulse := by unfold pulse; fun_prop
  have m := fun (x a : ℝ) (n : ℕ) => ((hasDerivAt_id' x).pow n).const_mul a
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => 8/3*x^3-4*x^4+8/5*x^5) _ (hc.intervalIntegrable _ _)]
    · norm_num
    · intro x _
      apply (((m x (8/3) 3).sub (m x 4 4)).add (m x (8/5) 5)).congr_deriv
      norm_num [pulse]
      ring
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => 32/5*x^5-64/3*x^6+192/7*x^7-16*x^8+32/9*x^9) _
      (((hc.pow 2).div_const 2).intervalIntegrable _ _)]
    · norm_num
    · intro x _
      have d := ((m x (32/5) 5).sub (m x (64/3) 6)).add (m x (192/7) 7)
      apply ((d.sub (m x 16 8)).add (m x (32/9) 9)).congr_deriv
      norm_num [pulse]
      ring

theorem packet_energy : startE packet = 32/315 := by
  rw [startE,six_terms]
  simp only [packet_values]
  norm_num [pulse_moments.2]

theorem packet_momentum : (∑ i, ∫ x in (0:ℝ)..1, packet i x) = 8/15 := by
  rw [six_terms]
  simp only [packet_values]
  norm_num [pulse_moments.1]

/-- Saturation is inactive for the sampled initial wave even if all
initial transverse energy thermalizes by the observation time. -/
theorem shockInput_bound (b : Branch) {t : ℝ} (ht : t ∈ slab) : shockInput b t ≤ 0.12 := by
  let d := Release.direct
  have ha : thinHeat b ≤ thinHeat d := by
    rcases b.property with h|h
    · exact le_of_eq (congrArg thinHeat (show b = d from Subtype.ext h))
    · have hk : 0.006 < thinHeat d-thinHeat b := thin_drop h
      linarith only [hk]
  have hv : emitted d ≤ 0.118 := by
    have hz := bracket d
    have he : loss solid (P x) (P x) = 0 := by simp [loss]
    have hw := (water_output d).2
    unfold contactP at hw
    have hs := direct_enclosure hz
    have h₁ : 0 ≤ root d - x := by unfold x; linarith only [hz.1]
    have h₂ : 0 ≤ x + root d := by unfold x; linarith only [hz.1]
    have hb : S x (root d) * loss solid (P x) (P (root d)) ≤ 0.116 := by
      rw [release_formula start_stretch (post hz).1]
      have hs' : 0 ≤ S x (root d) := by linarith only [hs.1]
      have hr := hz.2
      calc
        _ ≤ S x (root d) * ((root d-x)^3*(x+root d)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)) hs'
        _ ≤ 2.016*((0.982-x)^3*(x+0.982)) := by gcongr <;> first | exact hs.2 | norm_num [x]
        _ ≤ _ := by norm_num [x]
    rw [emitted,show d.val = x from rfl,he,mul_zero,contactP]
    linarith only [hw,hb]
  exact ((shockInput_mono b ht.2).trans_eq (shockInput_one b)).trans
    (ha.trans (by linarith only [hv,(thin_correction d).2]))

theorem unsaturated (b : Branch) {t : ℝ} (ht : t ∈ slab) :
    shockInput b t + startE packet < 1 := by
  rw [packet_energy]
  linarith only [shockInput_bound b ht]

theorem pulse_order {x y : ℝ} (hx : x ∈ slab)
    (h : (x ≤ y ∧ x+y ≤ 1) ∨ (y ≤ x ∧ 1 ≤ x+y)) :
    pulse x ≤ pulse y := by
  have ht : 0 ≤ x*(1-x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hu : x*(1-x) ≤ y*(1-y) := by
    rcases h with h|h
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]
  unfold pulse
  nlinarith only [pow_le_pow_left₀ ht hu 2]

/-- The maximum needs the midpoint exactly when it lies in the cell. -/
theorem pulse_cell {l r x : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hx : x ∈ Icc l r) :
    pulse x ∈ Icc (min (pulse l) (pulse r))
      (if 1/2 ∈ Icc l r then 1/2 else max (pulse l) (pulse r)) := by
  have h := hx.1.trans hx.2
  have hh : x ∈ slab := ⟨hl.trans hx.1,hx.2.trans hr⟩
  have ha : l ∈ slab := ⟨hl,h.trans hr⟩
  have hb : r ∈ slab := ⟨hl.trans h,hr⟩
  constructor
  · rcases le_total x (1/2) with hs|hs
    · exact min_le_of_left_le (pulse_order ha (.inl ⟨hx.1,by linarith only [hs,hx.1]⟩))
    · exact min_le_of_right_le (pulse_order hb (.inr ⟨hx.2,by linarith only [hs,hx.2]⟩))
  · split
    · exact (pulse_range x hh).2
    · next hm =>
      rcases le_total (1/2) l with hs|hs
      · exact le_max_of_le_left (pulse_order hh (.inr ⟨hx.1,by linarith only [hs,hx.1]⟩))
      · have hz : r < 1/2 := lt_of_not_ge (fun ht => hm ⟨hs,ht⟩)
        exact le_max_of_le_right (pulse_order hh (.inl ⟨hx.2,by linarith only [hz,hx.2]⟩))

end Kasumi.Bath
end
#print axioms Kasumi.Bath.shockInput_cont
#print axioms Kasumi.Bath.shockInput_components
#print axioms Kasumi.Bath.solid_output_pos
#print axioms Kasumi.Bath.shockInput_strict
#print axioms Kasumi.Bath.shockInput_mono
#print axioms Kasumi.Bath.shockInput_zero
#print axioms Kasumi.Bath.shockInput_one
#print axioms Kasumi.Bath.shockInput_pos
#print axioms Kasumi.Bath.packet_values
#print axioms Kasumi.Bath.pulse_range
#print axioms Kasumi.Bath.packet_fits
#print axioms Kasumi.Bath.pulse_moments
#print axioms Kasumi.Bath.packet_energy
#print axioms Kasumi.Bath.packet_momentum
#print axioms Kasumi.Bath.shockInput_bound
#print axioms Kasumi.Bath.unsaturated
#print axioms Kasumi.Bath.pulse_order
#print axioms Kasumi.Bath.pulse_cell
