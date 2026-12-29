import ImpactTwinMoment

/-! Strict convex order of the two released density profiles.
Affine weights agree by the boundary formulas. The chord through the
two density crossings then handles every continuous strictly convex
weight on the comparison interval. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set MeasureTheory

variable {o : Shot} {a b : Fluid} {S T : Stack} {x y s α β : ℝ}
  {f : ℝ → ℝ} {I : Set ℝ}

theorem mass_chord (hf : StrictConvexOn ℝ I f) (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y) :
    ∃ α β : ℝ, ∀ s ∈ I, (x < s ∧ s < y → f s < α + β*s) ∧
      (s < x ∨ y < s → α + β*s < f s) := by
  let k := (f y - f x)/(y-x)
  refine ⟨f x - k*x,k,fun s hs => ⟨?_,?_⟩⟩
  · rintro ⟨h,h'⟩
    have hp : (f s - f x)/(s-x) < k := hf.secant_strict_mono hx hs hy h.ne' hxy.ne' h'
    linarith only [(div_lt_iff₀ (sub_pos.mpr h)).mp hp]
  rintro (h|h)
  · have hp : (f s - f x)/(s-x) < k :=
      hf.secant_strict_mono hx hs hy h.ne hxy.ne' (h.trans hxy)
    linarith only [(div_lt_iff_of_neg (sub_neg.mpr h)).mp hp]
  have hp : k < (f s - f x)/(s-x) := hf.secant_strict_mono hx hy hs hxy.ne' (hxy.trans h).ne' h
  linarith only [(lt_div_iff₀ (sub_pos.mpr (hxy.trans h))).mp hp]

theorem convex_product (hr : DensityRays S T x y) (h : firstRay T < s)
    (hf : (x < s ∧ s < y → f s < α + β*s) ∧ (s < x ∨ y < s → α + β*s < f s)) :
    0 ≤ (f s - (α + β*s)) * (massDensity S s - massDensity T s) := by
  obtain ⟨h₁,_,h₂⟩ := hr.signs _ h
  rcases lt_trichotomy (massDensity S s) (massDensity T s) with k|k|k
  · exact (mul_pos_of_neg_of_neg (sub_neg.mpr (hf.1 (h₁.mp k))) (sub_neg.mpr k)).le
  · rw [k,sub_self,mul_zero]
  exact (mul_pos (sub_pos.mpr (hf.2 (h₂.mp k))) (sub_pos.mpr k)).le

namespace Twin

variable (p : Twin o a b S T)
include p

theorem residual_positive (hf : StrictConvexOn ℝ (Icc (firstRay T) S.water.v) f)
    (hc : ContinuousOn f (Icc (firstRay T) S.water.v)) :
    ∃ α β : ℝ, 0 < ∫ s in firstRay T..S.water.v,
      (f s - (α + β*s)) * (massDensity S s - massDensity T s) := by
  obtain ⟨x,y,h⟩ := p.density_rays
  have hl : firstRay T < x := p.heads.trans h.left.1
  have hxy := h.left.2.trans h.right.1
  have hr : y < S.water.v := h.right.2.trans p.nested.2.2.2
  have hw := hl.trans (hxy.trans hr)
  obtain ⟨α,β,he⟩ := mass_chord hf ⟨hl.le,(hxy.trans hr).le⟩ ⟨(hl.trans hxy).le,hr.le⟩ hxy
  have hk := (mass_continuous p.released.1).sub (mass_continuous p.released.2)
  have hu : Continuous (fun s => α + β*s) := by fun_prop
  refine ⟨α,β,intervalIntegral.integral_pos hw
    ((hc.sub hu.continuousOn).mul hk.continuousOn) ?_ ?_⟩
  · exact fun s hs => convex_product h hs.1 (he s (Ioc_subset_Icc_self hs))
  have hi : S.water.v ∈ Icc (firstRay T) S.water.v := ⟨hw.le,le_rfl⟩
  exact ⟨_,hi,mul_pos (sub_pos.mpr ((he _ hi).2 (.inr hr)))
    (sub_pos.mpr ((h.signs _ hw).2.2.mpr (.inr hr)))⟩

theorem convex_mass (hf : StrictConvexOn ℝ (Icc (firstRay T) S.water.v) f)
    (hc : ContinuousOn f (Icc (firstRay T) S.water.v)) :
    (∫ s in firstRay T..S.water.v, f s * massDensity T s) <
    (∫ s in firstRay T..S.water.v, f s * massDensity S s) := by
  have hw : firstRay T ≤ S.water.v := (ray_order T).trans p.nested.2.2.2.le
  obtain ⟨α,β,h⟩ := p.residual_positive hf hc
  have h₁ : IntervalIntegrable (fun s => f s * massDensity S s) volume (firstRay T) S.water.v :=
    (hc.mul (mass_continuous p.released.1).continuousOn).intervalIntegrable_of_Icc hw
  have h₂ : IntervalIntegrable (fun s => f s * massDensity T s) volume (firstRay T) S.water.v :=
    (hc.mul (mass_continuous p.released.2).continuousOn).intervalIntegrable_of_Icc hw
  have h₃ := (moment_continuous p.released.1 α β).intervalIntegrable
    (firstRay T) S.water.v (μ := volume)
  have h₄ := (moment_continuous p.released.2 α β).intervalIntegrable
    (firstRay T) S.water.v (μ := volume)
  have he : (fun s => (f s - (α + β*s)) * (massDensity S s - massDensity T s)) =
      (fun s => (f s * massDensity S s - f s * massDensity T s) -
        (massMoment S α β s - massMoment T α β s)) := by
    funext s
    unfold massMoment
    ring
  rw [he,intervalIntegral.integral_sub (h₁.sub h₂) (h₃.sub h₄),
    intervalIntegral.integral_sub h₁ h₂,intervalIntegral.integral_sub h₃ h₄,p.affine_mass,
    sub_self,sub_zero,sub_pos] at h
  exact h

end Twin

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.mass_chord
#print axioms Kasumi.Impact.Echo.convex_product
#print axioms Kasumi.Impact.Echo.Twin.residual_positive
#print axioms Kasumi.Impact.Echo.Twin.convex_mass
