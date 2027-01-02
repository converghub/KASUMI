import medium_fb_model

/-! A single rise and fall of the pressure profile. Compare work against
extrema of a*q so that either sign of the amplitude is allowed. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback
open Set

theorem pulse_compare {x y M : ℝ} {f W Z : ℝ → ℝ}
    (hf : ∀ u ∈ Icc x y, DifferentiableAt ℝ f u)
    (hw : ∀ u ∈ Icc x y, ∃ w, HasDerivAt W w u ∧ w ≤ deriv f u * Z u)
    (hd : ∀ u ∈ Ioo x y, deriv f u * Z u ≤ deriv f u * M)
    (t : ℝ) (ht : t ∈ Icc x y) :
    W t - f t * M ≤ W x - f x * M := by
  let G u := W u - f u * M
  have d (u : ℝ) (hu : u ∈ Icc x y) :
      HasDerivAt G (deriv W u - deriv f u * M) u := by
    obtain ⟨_,hw',_⟩ := hw u hu
    exact hw'.differentiableAt.hasDerivAt.sub ((hf u hu).hasDerivAt.mul_const M)
  have hm : AntitoneOn G (Icc x y) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun u hu => (d u hu).continuousAt.continuousWithinAt)
      (fun u hu => (d u (interior_subset hu)).hasDerivWithinAt) ?_
    intro u hu
    obtain ⟨_,hw',hle⟩ := hw u (interior_subset hu)
    rw [interior_Icc] at hu
    exact sub_nonpos.mpr (hw'.deriv.le.trans (hle.trans (hd u hu)))
  exact hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1

theorem pulse_floor {a r : ℝ} (ha : -1 < a) (hr : 0 < r)
    (h : (r-1)^2 ≤ (a-a*r)*r) : a/(1+a) ≤ a*r := by
  rw [div_le_iff₀ (show 0 < 1+a by linarith)]
  apply le_of_mul_le_mul_right _ hr
  linarith only [h, sq_nonneg (a*r+r-1)]

theorem pulse_bound {a c T : ℝ} {f q e : ℝ → ℝ} (ha : -1 < a) (hc : c ∈ Icc 0 T)
    (hf : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ f t) (hf0 : f 0 = 0) (hfc : f c = 1)
    (hfr : ∀ t ∈ Icc 0 T, f t ∈ Icc 0 1)
    (hu : ∀ t ∈ Ioo 0 c, 0 ≤ deriv f t) (hd : ∀ t ∈ Ioo c T, deriv f t ≤ 0)
    (hq : ContinuousOn q (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < q t) (he0 : e 0 = 0)
    (hb : ∀ t ∈ Icc 0 T, (q t - 1)^2 ≤ 2 * e t * q t)
    (hw : ∀ t ∈ Icc 0 T, ∃ w, HasDerivAt (fun u => 2*e u + f u*(a*q u)) w t ∧
      w ≤ deriv f t * (a*q t)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    a/(1+a) ≤ a*q t ∧ 2*e t ≤ a^2/(1+a) ∧ (1+a)*(q t-1)^2 ≤ a^2*q t := by
  let Z u := a * q u
  let W u := 2 * e u + f u * Z u
  have hz : ContinuousOn Z (Icc 0 T) := continuousOn_const.mul hq
  have iu : Icc 0 c ⊆ Icc 0 T := Icc_subset_Icc_right hc.2
  have idn : Icc c T ⊆ Icc 0 T := Icc_subset_Icc_left hc.1
  obtain ⟨x,hx,hmx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hc.1) (hz.mono iu)
  have hup (u : ℝ) (hu' : u ∈ Icc 0 c) : W u ≤ f u * Z x := by
    have h := pulse_compare (W:=W) (Z:=Z) (M:=Z x) (x:=0) (y:=c) (f:=f)
      (fun v hv => hf v (iu hv)) (fun v hv => hw v (iu hv))
      (fun v hv => mul_le_mul_of_nonneg_left (hmx (Ioo_subset_Icc_self hv)) (hu v hv)) u hu'
    have hw0 : W 0 = 0 := by simp [W, he0, hf0]
    simpa only [hw0, hf0, zero_mul, sub_zero, sub_nonpos] using h
  have hmx' : Z x = a := by
    have hx0 : 2 * e x ≤ 0 := by
      have h := hup x hx
      unfold W at h
      linarith only [h]
    have hxs := (hb x (iu hx)).trans (mul_nonpos_of_nonpos_of_nonneg hx0 (hp x (iu hx)).le)
    have hxe := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hxs (sq_nonneg _)))
    simp [Z, hxe]
  obtain ⟨y,hy,hmy⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (hc.1.trans hc.2)) hz
  have hya : Z y ≤ a := (hmy (iu hx)).trans_eq hmx'
  have hwc : W c ≤ a := by
    simpa only [hfc, one_mul, hmx'] using hup c (right_mem_Icc.mpr hc.1)
  have hall (u : ℝ) (hu' : u ∈ Icc 0 T) : W u - f u * Z y ≤ a - Z y := by
    rcases le_total u c with huc|hcu
    · have h := hup u ⟨hu'.1,huc⟩
      rw [hmx'] at h
      linarith only [h, mul_le_mul_of_nonneg_right (hfr u hu').2 (sub_nonneg.mpr hya)]
    · have h := pulse_compare (W:=W) (Z:=Z) (M:=Z y) (x:=c) (y:=T) (f:=f)
        (fun v hv => hf v (idn hv)) (fun v hv => hw v (idn hv))
        (fun v hv => mul_le_mul_of_nonpos_left (hmy (idn (Ioo_subset_Icc_self hv))) (hd v hv))
        u ⟨hcu,hu'.2⟩
      rw [hfc, one_mul] at h
      exact h.trans (sub_le_sub_right hwc _)
  have he (u : ℝ) (hu' : u ∈ Icc 0 T) : 2 * e u ≤ a - Z y := by
    have h := hall u hu'
    unfold W at h
    linarith only [h, mul_le_mul_of_nonneg_left (hmy hu') (hfr u hu').1]
  have hmin : a/(1+a) ≤ Z y :=
    pulse_floor ha (hp y hy) ((hb y hy).trans (mul_le_mul_of_nonneg_right (he y hy) (hp y hy).le))
  have hpa : 0 < 1+a := by linarith only [ha]
  have hem : 2 * e t ≤ a^2/(1+a) := by
    have hle := (he t ht).trans (sub_le_sub_left hmin a)
    refine hle.trans_eq ?_
    field_simp
    ring
  refine ⟨hmin.trans (hmy ht), hem, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right ((le_div_iff₀ hpa).mp hem) (hp t ht).le
  linarith only [mul_le_mul_of_nonneg_left (hb t ht) hpa.le, hmul]

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.pulse_compare
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.pulse_floor
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.pulse_bound
