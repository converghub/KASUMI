import ImpactEnvelopeFeasible

/-! A single observation gives a finite bracket, even without a dominating mixture. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {p : Plane} {f F : Plane → ℝ} {S : Set Plane} {t u P T : ℝ}


theorem parabola (ht : 0 < t) (a b x y : ℝ) :
    P*x + T*y - penalty t P T a b ≤ a*x+b*y+(x^2+y^2)/(2*t) := by
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  unfold penalty
  linear_combination sq_nonneg (t*(P-a)-x) + sq_nonneg (t*(T-b)-y)

theorem window_inside (ht : 0 < t) (hn : p ∉ S) {x : Plane} (hx : x ∈ S) :
    Window t p f S ⊆ Ioo (tangent f x p)
      (tangent f x p + ((x 0-p 0)^2+(p 1-x 1)^2)/(2*t)) := by
  rintro _ ⟨F,hF,he,rfl⟩
  have h := allows_of_fit ht hF he hn x hx
  have hq := parabola (P := pval F p) (T := tval F p) ht
    (pval f x) (tval f x) (x 0-p 0) (p 1-x 1)
  have hh : 0 ≤ penalty t (pval F p) (tval F p) (pval f x) (tval f x) := by
    unfold penalty
    positivity
  rw [mem_Ioo,tangent_plane]
  unfold Allows at h
  constructor <;> linarith

theorem open_segment {U : Set ℝ} (hu : IsOpen U) (hc : OrdConnected U)
    (he : U.Nonempty) (hl : BddBelow U) (hr : BddAbove U) :
    U = Ioo (sInf U) (sSup U) := by
  ext x
  constructor
  · intro hx
    obtain ⟨d,hd,hb⟩ := Metric.isOpen_iff.mp hu x hx
    have lm : x - d/2 ∈ U := hb (by rw [Metric.mem_ball, Real.dist_eq,abs_lt]; constructor <;> linarith)
    have rm : x + d/2 ∈ U := hb (by rw [Metric.mem_ball, Real.dist_eq,abs_lt]; constructor <;> linarith)
    exact ⟨(csInf_lt_iff hl he).mpr ⟨_,lm,by linarith⟩,
      (lt_csSup_iff hr he).mpr ⟨_,rm,by linarith⟩⟩
  · intro hx
    obtain ⟨y,hy,h₁⟩ := (csInf_lt_iff hl he).mp hx.1
    obtain ⟨z,hz,h₂⟩ := (lt_csSup_iff hr he).mp hx.2
    exact hc.out hy hz ⟨h₁.le,h₂.le⟩

theorem window_span (ht : 0 < t) (hs : IsCompact S) (hf : BoundedLaw t f)
    (hn : p ∉ S) (he : S.Nonempty) :
    Window t p f S = Ioo (sInf (Window t p f S)) (sSup (Window t p f S)) := by
  obtain ⟨x,hx⟩ := he
  have hm := window_inside (f := f) ht hn hx
  exact open_segment (window_open ht hs hf hn) (window_convex ht hs hf hn).ordConnected
    ⟨_,window_member hf⟩ (bddBelow_Ioo.mono hm) (bddAbove_Ioo.mono hm)

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.parabola
#print axioms Kasumi.Impact.Envelope.window_inside
#print axioms Kasumi.Impact.Envelope.open_segment
#print axioms Kasumi.Impact.Envelope.window_span
