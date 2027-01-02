import medium_ann_inverse_noise

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus

structure TapBounds (H q m u v ε : ℝ) (p r : Taps) (f g : Dissipation) : Prop where
  darcy : |f.darcy - g.darcy| ≤ 2*ε*viscWeight H q u / tapDet H q m u
  liquid : |f.liquid - g.liquid| ≤ 2*ε*darcyWeight H q u / tapDet H q m u
  solid : |f.solid - g.solid| ≤ 2*ε / viscWeight H u v
  sleeve : |f.sleeve - g.sleeve| ≤ ε * (1 + |p.force / p.slip|) / (p.slip - ε)
  friction : |p.force * p.slip - r.force * r.slip| ≤ ε * (|p.force| + |p.slip| + ε)

theorem tap_bounds {b t L A ε : ℝ} (hb : 0 < b) (ht : 0 < t) (hL : 0 < L)
    (hA : 0 < A) (ρl ρs G : ℝ) {p r : Taps} (h : TapNoise ε p r) (he : ε < p.slip) :
    TapBounds (rate b t) (face b t) (radius b t (L/2)) (radius b t L) (radius b t (L+A)) ε
      p r (recoverTaps b t L A ρl ρs G p) (recoverTaps b t L A ρl ρs G r) := by
  obtain ⟨hH,hq,hm,hu,hv⟩ := ordered_taps hb ht hL hA
  obtain ⟨ha,hb',_⟩ := tap_band hH hq hm
  obtain ⟨hc,hd,_⟩ := tap_band hH (hq.trans hm) hu
  have hV := (tap_band hH ((hq.trans hm).trans hu) hv).2.1
  have hD := tap_det_pos hH hq hm hu
  have h₁ := tap_diff h.middle h.inner (inertial b t ρl (face b t) (radius b t (L/2)))
  have h₂ := tap_diff h.bond h.middle (inertial b t ρl (radius b t (L/2)) (radius b t L))
  have h₃ := tap_diff h.outer h.bond (inertial b t ρs (radius b t L) (radius b t (L+A)))
  obtain ⟨hr,hf⟩ := sleeve_error h.force h.slip he
  refine ⟨?_, ?_, ?_, hr, hf⟩
  · have hx := contrast_error hb' hd hD h₂ h₁
    rw [visc_weight_add] at hx
    exact hx
  · have hx := contrast_error hc ha hD h₁ h₂
    rw [darcy_weight_add] at hx
    exact hx
  · dsimp only [recoverTaps,fitBands]
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hV]
    exact div_le_div_of_nonneg_right h₃ hV.le

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.tap_bounds
