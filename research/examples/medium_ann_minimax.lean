import medium_ann_minimax_pair

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus

/-! The infimum over all estimators is attained by the contrast formulas.
Only the two differences are observed. The positive coefficients have
no further prior bounds. -/

def dragEstimate (H q m u x y : ℝ) :=
  H*darcyWeight H q u*contrast (viscWeight H q m) (viscWeight H m u) y x (tapDet H q m u)

def viscousEstimate (H q m u x y : ℝ) :=
  H*viscWeight H q u*contrast (darcyWeight H m u) (darcyWeight H q m) x y (tapDet H q m u)

structure Minimax (H q m u ε : ℝ) : Prop where
  upper : ∀ α μ x y, LiquidData H q m u ε α μ x y →
    |dragEstimate H q m u x y - H*darcyWeight H q u*α| ≤ liquidCap H q m u ε ∧
    |viscousEstimate H q m u x y - H*viscWeight H q u*μ| ≤ liquidCap H q m u ε
  drag : ∀ g : ℝ → ℝ → ℝ, ∃ α μ x y, LiquidData H q m u ε α μ x y ∧
    liquidCap H q m u ε ≤ |g x y - H*darcyWeight H q u*α|
  viscous : ∀ g : ℝ → ℝ → ℝ, ∃ α μ x y, LiquidData H q m u ε α μ x y ∧
    liquidCap H q m u ε ≤ |g x y - H*viscWeight H q u*μ|

theorem minimax {H q m u ε : ℝ} (hH : 0 < H) (hq : 0 < q) (hm : q < m)
    (hu : m < u) (he : 0 < ε) : Minimax H q m u ε := by
  obtain ⟨a,b,a',b',X,Y,h₁,h₂,hd,hv⟩ := liquid_pair hH hq hm hu he
  constructor
  · rintro α μ x y ⟨_,_,e₀,e₁,e₂,h₀,h₁',h₂',hx,hy⟩
    obtain ⟨ha,hb,_⟩ := tap_band hH hq hm
    obtain ⟨hc,hd',_⟩ := tap_band hH (hq.trans hm) hu
    obtain ⟨hA,hB,_⟩ := tap_band hH hq (hm.trans hu)
    have hD := tap_det_pos hH hq hm hu
    let v := α*darcyWeight H q m + μ*viscWeight H q m
    let w := α*darcyWeight H m u + μ*viscWeight H m u
    have h₃ : |x-v| ≤ 2*ε := by
      change x = v + _ at hx
      rw [hx, add_sub_cancel_left, two_mul]
      exact (abs_sub _ _).trans (add_le_add h₁' h₀)
    have h₄ : |y-w| ≤ 2*ε := by
      change y = w + _ at hy
      rw [hy, add_sub_cancel_left, two_mul]
      exact (abs_sub _ _).trans (add_le_add h₂' h₁')
    constructor
    · have h := contrast_error hb hd' hD h₄ h₃
      have exactA : contrast (viscWeight H q m) (viscWeight H m u) w v (tapDet H q m u) = α := by
        unfold contrast
        apply (div_eq_iff hD.ne').mpr
        unfold tapDet v w
        ring
      rw [exactA,visc_weight_add] at h
      rw [dragEstimate,← mul_sub,abs_mul,abs_of_pos (mul_pos hH hA)]
      exact (mul_le_mul_of_nonneg_left h (mul_pos hH hA).le).trans_eq (by unfold liquidCap; ring)
    · have h := contrast_error hc ha hD h₃ h₄
      have exactB : contrast (darcyWeight H m u) (darcyWeight H q m) v w (tapDet H q m u) = μ := by
        unfold contrast
        apply (div_eq_iff hD.ne').mpr
        unfold tapDet v w
        ring
      rw [exactB,darcy_weight_add] at h
      rw [viscousEstimate,← mul_sub,abs_mul,abs_of_pos (mul_pos hH hB)]
      exact (mul_le_mul_of_nonneg_left h (mul_pos hH hB).le).trans_eq (by unfold liquidCap; ring)
  · intro g
    rcases two_point_error hd (g X Y) with h|h
    · exact ⟨a,b,X,Y,h₁,h⟩
    · exact ⟨a',b',X,Y,h₂,h⟩
  · intro g
    rcases two_point_error hv (g X Y) with h|h
    · exact ⟨a',b',X,Y,h₂,h⟩
    · exact ⟨a,b,X,Y,h₁,h⟩

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.minimax
