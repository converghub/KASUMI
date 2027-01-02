import medium_ann_field_rates
import medium_ann_gas_bulk

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

open Driven Wave

/-- All downstream labels and angles. The last component is minus
the azimuthal vorticity, with the physical radial derivative. -/
structure FieldError (R V X : ℝ → ℝ) (u t : ℝ) : Prop where
  position : |t^2*X u - t^2*centerX u| ≤ t^2*(16/10^12)
  state : ∀ θ z : ℝ,
    let g := tube (tailK 2) R V spiral t (t^2*X u) θ z
    |g.ρ - t^2*centerR u| ≤ t^2*(52/10^12) ∧
    |g.p - t^4*(5/4)*(centerR u)^2/2| ≤ t^4*(163/10^12) ∧
    |g.v 0 - t*(1-u+2*centerX u)| ≤ t*(32/10^12) ∧
    |g.v 1 - sampleU u t (centerX u) (centerR u) θ| ≤ t^6*(92/10^12)*(2+t^6*6)/16 ∧
    g.v 2 = 0 ∧
    |deriv (fun r => (tube (tailK 2) R V spiral t r θ z).v 1) (t^2*X u) -
      sampleD u t (centerX u) (centerR u) θ| ≤ 6*t^4*(92/10^12)*(1+t^6*6)/8

theorem field_error {b : ℝ} {R V X : ℝ → ℝ} (hr : RingResolved 2 b R V)
    (hc : RingChart 2 b R V X) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1)
    (t : ℝ) (ht : 0 < t) : FieldError R V X u t := by
  have hx := (uniform_box hr hc u hu).1
  have ht₂ : |t^2| ≤ t^2 := (abs_of_pos (by positivity)).le
  constructor
  · rw [← mul_sub]
    exact bounded_product ht₂ hx
  intro θ z
  have hk : tailK 2 = 5/4 := by norm_num [tailK,tailP,ratio]
  have hm : 0 < tailK 2 := tailK_pos (by norm_num)
  have hu' : u ∈ Icc 0 (slip 2) := by norm_num [slip,ratio]; exact hu
  have hl := hr.eqs _ (hc.inside hu')
  have hd : t^2*X u/t^2 = X u := mul_div_cancel_left₀ _ (pow_ne_zero 2 ht.ne')
  have he := (bulk (r:=t^2*X u) hm periodic_shear.1 ht (by rw [hd]; exact hl) θ z).curl
  obtain ⟨hr',hs,hv⟩ := density_box hr hc u hu
  have hy : |X u+centerX u| ≤ 2 := by
    have ha := (hc.inside hu').2.trans hr.extent
    norm_num [front,slip,ratio] at ha
    rw [abs_le] at hx ⊢
    constructor <;> linarith [hl.1]
  obtain ⟨hp,hy',hg⟩ := radial_errors θ ht hu hx hy hr' hs
  dsimp only
  rw [he,hd,hv,add_sub_cancel_right]
  have hg' : 0 < t ∧ 0 < R (X u) ∧ 0 < tailK 2 := ⟨ht,hl.2.1,hm⟩
  have hslope (a : ℝ) : deriv (fun s => spiral (s,θ)) a = (Real.cos θ+a)/8 :=
    sample_slope a (Real.cos θ)
  rw [hslope]
  refine ⟨?_,?_,?_,?_,?_,hg⟩ <;>
    simp only [tube,hd,hv,add_sub_cancel_right,gasState,dif_pos hg']
  · rw [← mul_sub]
    exact bounded_product ht₂ hr'
  · rw [hk]; exact hp
  · change |t*(1-u+2*X u)-t*(1-u+2*centerX u)| ≤ _
    rw [show t*(1-u+2*X u)-t*(1-u+2*centerX u) = t*(2*(X u-centerX u)) by ring]
    exact bounded_product (abs_of_pos ht).le ((bounded_product (le_refl _) hx).trans (by norm_num))
  · exact hy'
  · rfl

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.field_error
