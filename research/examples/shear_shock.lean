import shear_kinematics
import release_shear

/-! The water shock crosses a moving shear field. The left and right
derivatives are taken in the current axial coordinate, using the inverse
of the same placement that defines the material motion. -/
noncomputable section
namespace Kasumi.Antiplane
open Set Kasumi.Transmission Kasumi.Release Filter
open scoped Topology

def transverseAt (b : Branch) (t y : ℝ) :=
  lateralVelocity (wave (contactP b) unitPulse) t (Function.invFun (trajectory b t) y)

theorem upstream_position (b : Branch) {t X : ℝ} (ht : t ∈ Icc 0 (hit b))
    (h : X ≤ point (back b) t) : column b t X = X := by
  have hz := zero_width (time_order b ht).2.2 h
  have hw : weighted stretch (ramp X) (pattern b edge) t = 0 := by
    simp only [weighted,List.map_cons,List.sum_cons] at hz
    simp only [pattern,weighted,List.map_cons,List.sum_cons,hz,ramp_off h]
    simp [surface,contact,stretch,J_base]
  simp [column,place,hw,gasState,stretch,J_base]

theorem rising_slope {q : ℝ} (h : q ∈ Ioo (0:ℝ) 0.5) : 0 < deriv unitPulse q := by
  rw [(pulse_derivative (q := q) ⟨h.1.le,by linarith only [h.2]⟩).deriv,pulseGradient]
  have h₁ := h.1
  have h₂ : 0 < 1-q := by linarith only [h.2]
  have h₃ : 0 < 1-2*q := by linarith only [h.2]
  positivity

theorem crossing_zone (b : Branch) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 0.1) :
    t ∈ Icc 0 (hit b) ∧ point (back b) t ∈ Ioo edge 0 ∧
    dx (vf (contactP b) unitPulse) t (point (back b) t) < 0 := by
  obtain ⟨⟨hh,hl⟩,he⟩ := arrival b
  unfold edge at he
  have hd : 0 < hit b := by linarith only [hh]
  have h₁ : -1 < (back b).d := by
    apply lt_of_mul_lt_mul_right _ hd.le
    linarith only [hh,he]
  have h₂ : (back b).d < -2/3 := by
    apply lt_of_mul_lt_mul_right _ hd.le
    linarith only [hl,he]
  let X := point (back b) t
  have hx : X = (back b).d*t := zero_add _
  have hu := mul_lt_mul_of_pos_right h₁ ht.1
  have hv := mul_lt_mul_of_pos_right h₂ ht.1
  have ha := rising_slope (q := t-4*X)
    ⟨by linarith only [ht.1,hv,hx],by linarith only [ht.2,hu,hx]⟩
  have hb := rising_slope (q := -t-4*X)
    ⟨by linarith only [ht.1,hv,hx],by linarith only [ht.2,hu,hx]⟩
  have hc : HasDerivAt unitPulse 0 (t+4*X) := by
    apply (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show t+4*X < 0 by linarith only [hv,hx,ht.1])] with q hq
    exact pulse_support q (Or.inl hq.le)
  refine ⟨⟨ht.1.le,by linarith only [ht.2,hh]⟩,?_,?_⟩
  · change X ∈ Ioo (-0.5:ℝ) 0
    exact ⟨by linarith only [ht.2,hu,hx],by linarith only [ht.1,hv,hx]⟩
  · rw [(water_rates _ pulse_smooth t X).1,hc.deriv,mul_zero,sub_zero]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
      (show 0 < decay t by unfold decay; linarith only [ht.2])) (add_pos ha hb)

/-- The trace transfer only uses the local transverse derivative
and the two affine pieces of the normal placement. -/
theorem material_traces (b : Branch) {t X s : ℝ} (ht : t ∈ Icc 0 (hit b))
    (hx : X ∈ Ioo edge 0) (hf : X = point (back b) t) {W V : ℝ → ℝ}
    (hv : HasDerivAt W s X) (hw : ∀ Y ∈ Ioo edge 0, V Y = W Y) :
    let U := fun y => V (Function.invFun (trajectory b t) y)
    HasDerivWithinAt U s (Iic X) X ∧
    HasDerivWithinAt U (s/J water (contactP b)) (Ici X) X := by
  have hp := (post (bracket b)).2
  have hj : 0 < J water (contactP b) := (stretch_spec water hp.1.le).1.1
  have he : trajectory b t = column b t := if_pos ht.2
  have hi : Function.Injective (column b t) :=
    (increasing (connected b edge) (time_order b ht)).injective
  have hs : column b t X = X := upstream_position b ht hf.le
  have hu (y Z : ℝ) (hz : Z ∈ Ioo edge 0) (hy : column b t Z = y) :
      V (Function.invFun (trajectory b t) y) = W Z := by
    rw [he,← hy,Function.leftInverse_invFun hi Z,hw _ hz]
  constructor
  · apply hv.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (show X ∈ Iic X from le_refl X)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx.1)] with y hy hy'
    exact hu y y ⟨hy',lt_of_le_of_lt hy hx.2⟩ (upstream_position b ht (le_trans hy hf.le))
  · let Q (y : ℝ) := X + (y-X)/J water (contactP b)
    have hc : Continuous Q := by unfold Q; fun_prop
    have h : ∀ᶠ y in 𝓝 X, Q y ∈ Ioo edge 0 :=
      hc.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa [Q] using hx))
    apply (curl_trace (x := X) hv hj).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _
      (le_refl X)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h] with y hy hq
    have hl : point (back b) t ≤ Q y := by
      rw [← hf]
      exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hy) hj.le)
    apply hu y (Q y) hq
    rw [water_position b ht ⟨hl,hq.2.le⟩]
    rw [water_position b ht ⟨hf.ge,hx.2.le⟩] at hs
    dsimp [Q]
    rw [mul_add,mul_div_cancel₀ _ hj.ne']
    linarith only [hs]

theorem shock_traces (b : Branch) {t X : ℝ} (ht : t ∈ Icc 0 (hit b))
    (hx : X ∈ Ioo edge 0) (hf : X = point (back b) t) :
    let s := dx (vf (contactP b) unitPulse) t X
    HasDerivWithinAt (transverseAt b t) s (Iic X) X ∧
    HasDerivWithinAt (transverseAt b t) (s/J water (contactP b)) (Ici X) X := by
  have hv := (solve_wave (p := contactP b) (post (bracket b)).2
    pulse_smooth pulse_support).1.water.vel.space t X
  apply material_traces b ht hx hf hv
  intro Z hz
  unfold edge at hz
  rw [lateralVelocity,if_neg (not_lt_of_ge hz.1.le),if_pos hz.2]

theorem shock_curl (b : Branch) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 0.1) :
    let X := point (back b) t
    let V := transverseAt b t
    let s := dx (vf (contactP b) unitPulse) t X
    0 < (back b).heat ∧ trajectory b t X = X ∧
    HasDerivWithinAt V s (Iic X) X ∧
    HasDerivWithinAt V (s/J water (contactP b)) (Ici X) X ∧
    s/J water (contactP b) < s ∧ s < 0 := by
  obtain ⟨ht',hx,hs⟩ := crossing_zone b ht
  obtain ⟨hl,hr⟩ := shock_traces b ht' hx rfl
  have hp : 1 < contactP b := (post (bracket b)).2.1
  have hj := (stretch_spec water hp.le).1.1
  have hk : J water (contactP b) < 1 := by
    simpa only [J_base] using J_falls water (le_refl (1:ℝ)) hp.le hp
  refine ⟨(back_ok b).2,?_,hl,hr,(div_lt_iff₀ hj).mpr ?_,hs⟩
  · rw [trajectory,if_pos ht'.2]
    exact upstream_position b ht' le_rfl
  · simpa only [mul_one] using mul_lt_mul_of_neg_left hk hs

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.upstream_position
#print axioms Kasumi.Antiplane.rising_slope
#print axioms Kasumi.Antiplane.crossing_zone
#print axioms Kasumi.Antiplane.material_traces
#print axioms Kasumi.Antiplane.shock_traces
#print axioms Kasumi.Antiplane.shock_curl
