import ImpactTwinLog

/-! Exact zero set of the density contrast inside the larger fan.
The two rays of equal density bracket the single ray of equal velocity.
The clipped density contrast is strictly negative on the last plateau. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Real Set

variable {o : Shot} {a b : Fluid} {S T : Stack} {s : ℝ}

structure DensityRays (S T : Stack) (x y : ℝ) : Prop where
  left : x ∈ Ioo (firstRay S) (velocityRay S T)
  right : y ∈ Ioo (velocityRay S T) (lastRay T)
  signs : ∀ s, firstRay T < s →
    (massDensity S s < massDensity T s ↔ x < s ∧ s < y) ∧
    (massDensity S s = massDensity T s ↔ s = x ∨ s = y) ∧
    (massDensity T s < massDensity S s ↔ s < x ∨ y < s)

namespace Twin

variable (p : Twin o a b S T)
include p

theorem early_gap (h : s ∈ Ioc (firstRay T) (firstRay S)) : logGap S T s < 0 := by
  have hu : s ≤ lastRay T := (h.2.trans (ray_order S)).trans p.tips.le
  have hv := line_falling p.released.2 (ray_order T) hu h.1
  rw [lineLog,lineLog,(line_start p.released.2).2,←p.gas_density] at hv
  rw [logGap,massDensity,massDensity,ray_inner ⟨h.1.le,hu⟩,ray_before h.2,
    (line_start p.released.1).2,sub_neg]
  exact hv

theorem late_gap (h : lastRay T ≤ s) : logGap S T s < 0 := by
  have k : lastRay S ≤ s := p.tips.le.trans h
  rw [logGap,massDensity,massDensity,ray_after h,ray_after k,
    (line_end p.released.2).2,(line_end p.released.1).2,sub_neg]
  exact Real.log_lt_log (T.gas.out T.liquid.load).density p.density

theorem log_roots :
    ∃ x ∈ Ioo (firstRay S) (velocityRay S T),
    ∃ y ∈ Ioo (velocityRay S T) (lastRay T),
      ∀ s, firstRay T < s → RootSigns (logGap S T) x y s := by
  have h : 0 < logGap S T (velocityRay S T) :=
    sub_pos.mpr (Real.log_lt_log (mass_positive p.released.1 _) p.density_at_meeting)
  have hc : Continuous (logGap S T) :=
    (log_continuous p.released.2).sub (log_continuous p.released.1)
  obtain ⟨x,hx,y,hy,he⟩ := two_roots ⟨p.velocity_inner.1,p.velocity_large.2⟩
    (p.early_gap ⟨p.heads,le_rfl⟩) h (p.late_gap le_rfl) hc.continuousOn p.gap_peak
  refine ⟨x,hx,y,hy,fun s hs => ?_⟩
  rcases le_or_gt s (firstRay S) with hl|hl
  · exact root_outside (.inl (hl.trans_lt hx.1)) (hx.2.trans hy.1) (p.early_gap ⟨hs,hl⟩)
  rcases le_or_gt (lastRay T) s with hr|hr
  · exact root_outside (.inr (hy.2.trans_le hr)) (hx.2.trans hy.1) (p.late_gap hr)
  exact he s ⟨hl.le,hr.le⟩

theorem density_rays : ∃ x y : ℝ, DensityRays S T x y := by
  obtain ⟨x,hx,y,hy,h⟩ := p.log_roots
  refine ⟨x,y,hx,hy,fun s hs => ?_⟩
  have hp := mass_positive p.released.1 s
  have hq := mass_positive p.released.2 s
  obtain ⟨h₁,h₂,h₃⟩ := h s hs
  rw [logGap,sub_pos,Real.log_lt_log_iff hp hq] at h₁
  rw [logGap,sub_eq_zero,eq_comm] at h₂
  rw [logGap,sub_neg,Real.log_lt_log_iff hq hp] at h₃
  exact ⟨h₁,(Real.log_injOn_pos.eq_iff hp hq).symm.trans h₂,h₃⟩

theorem unique_rays : ∃! q : ℝ × ℝ, DensityRays S T q.1 q.2 := by
  obtain ⟨x,y,h⟩ := p.density_rays
  refine ⟨(x,y),h,?_⟩
  rintro ⟨v,w⟩ k
  have hv : firstRay T < v := p.heads.trans k.left.1
  have hw : firstRay T < w := p.velocity_large.1.trans k.right.1
  have hx := (h.signs v hv).2.1.mp ((k.signs v hv).2.1.mpr (.inl rfl))
  have hy := (h.signs w hw).2.1.mp ((k.signs w hw).2.1.mpr (.inr rfl))
  exact Prod.ext (hx.resolve_right (k.left.2.trans h.right.1).ne)
    (hy.resolve_left (h.left.2.trans k.right.1).ne')

end Twin

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.Twin.early_gap
#print axioms Kasumi.Impact.Echo.Twin.late_gap
#print axioms Kasumi.Impact.Echo.Twin.log_roots
#print axioms Kasumi.Impact.Echo.Twin.density_rays
#print axioms Kasumi.Impact.Echo.Twin.unique_rays
