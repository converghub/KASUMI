import medium_acc_field_rates
import medium_acc_bulk

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Set Wave

/-- Simultaneous errors at matched labels of the downstream gas. These
bounds compare a moving point and its field to the rational polynomial
reconstruction. They do not compare traces on opposite sides of a jump. -/
structure FieldError (R V X : ℝ → ℝ) (u t : ℝ) : Prop where
  position : |t^2*X u - t^2*centerX u| ≤ 8/10^10
  state : ∀ y z : ℝ, |z| ≤ 1 →
    let g := stream (tailK 2) R V sampleShear t (t^2*X u) y z
    |g.ρ - t^2*centerR u| ≤ 7/10^10 ∧
    |g.p - t^4*(5/4)*(centerR u)^2/2| ≤ 22/10^10 ∧
    |g.v 0 - t*(1-u+2*centerX u)| ≤ 16/10^10 ∧
    |g.v 1 - crossAt u t (centerR u) z| ≤ 4/10^10 ∧ g.v 2 = 0 ∧
    |vorticityZ (stream (tailK 2) R V sampleShear) t (t^2*X u) y z -
      curlAt u t (centerR u) z| ≤ 21/10^10

theorem field_error {b : ℝ} {R V X : ℝ → ℝ} (hr : Resolved 2 b R V)
    (hc : Chart 2 b R V X) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1)
    (t : ℝ) (ht : t ∈ Icc (1/2:ℝ) 1) : FieldError R V X u t := by
  have ht₀ : 0 < t := by linarith [ht.1]
  have ht' : |t| ≤ 1 := by rw [abs_of_pos ht₀]; exact ht.2
  have hx := (uniform_box hr hc u hu).1
  constructor
  · rw [← mul_sub]
    exact scaling hx ht' 2
  intro y z hz
  have hk : tailK 2 = 5/4 := by norm_num [tailK,tailP,ratio]
  have hm : 0 < tailK 2 := tailK_pos (by norm_num)
  have hu' : u ∈ Icc 0 (slip 2) := by norm_num [slip,ratio]; exact hu
  have hl := hr.eqs _ (hc.inside hu')
  have hd : t^2*X u/t^2 = X u := mul_div_cancel_left₀ _ (pow_ne_zero 2 ht₀.ne')
  have hF : ContDiff ℝ 1 sampleShear :=
    ((contDiff_snd.mul contDiff_fst).add ((contDiff_fst.pow 2).div_const 2)).div_const 8
  have hc' := (bulk (x:=t^2*X u) hm hF ht₀ (by rw [hd]; exact hl) y z).curl
  obtain ⟨hr',hs,hv⟩ := density_box hr hc u hu
  obtain ⟨hp,hy,hc''⟩ := sampled_errors hu ht' hr' hs z hz
  dsimp only
  rw [hc',hd,hv,add_sub_cancel_right,sample_slope]
  have hg : 0 < t ∧ 0 < R (X u) ∧ 0 < tailK 2 := ⟨ht₀,hl.1,hm⟩
  refine ⟨?_,?_,?_,?_,?_,hc''⟩ <;>
    simp only [stream,hd,hv,add_sub_cancel_right,gasState,dif_pos hg]
  · rw [← mul_sub]
    exact scaling hr' ht' 2
  · rw [hk]
    exact hp
  · change |t*(1-u+2*X u)-t*(1-u+2*centerX u)| ≤ _
    rw [show t*(1-u+2*X u)-t*(1-u+2*centerX u) = t*(2*(X u-centerX u)) by ring]
    have he := bounded_product ht' (bounded_product (le_refl |(2:ℝ)|) hx)
    rw [abs_of_pos (by norm_num : (0:ℝ)<2)] at he
    linarith
  · exact hy
  · rfl

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.field_error
