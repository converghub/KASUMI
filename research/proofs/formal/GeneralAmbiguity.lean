import GeneralOverlay
import GeneralHiddenReading

/-! A continuum of weak solutions above any fixed background with a
measured, sharp ambiguity in two heat channels. -/
noncomputable section
namespace Kasumi.General
open Coupled MeasureTheory Finset

variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I]
  {p : Flow C E I} {φ : Scalar} (b c U : ℝ)

def Geometry.window (g : Geometry C E) (ψ : Scalar) :=
  ∑ a, ∫ x in g.cell a, ψ x

omit [Fintype C] in
theorem overlay_finite (t : Test p.geo.zone φ) (h : FiniteHeat p φ) :
    FiniteHeat (p.overlay b c U) φ := by
  have hg : (p.overlay b c U).geo = p.geo := rfl
  obtain ⟨pr,sh,sl⟩ := overlay_sheets p b c U
  constructor
  · simpa only [Geometry.bulkOK, hg, overlay_compression] using h.compression
  · simpa only [Geometry.bulkOK, hg, overlay_drag] using h.drag
  · intro k a
    have hi := (t.smooth.continuous.integrable_of_hasCompactSupport (μ := volume) t.compact).restrict
      (s := p.geo.cell a)
    cases k
    · simp only [overlay_visc, Hidden.mix_fluid, add_mul, hg]
      exact (h.visc false a).add'' (hi.const_mul _)
    · simp only [overlay_visc, Hidden.mix_solid, add_mul, hg]
      exact (h.visc true a).add'' ((hi.const_mul _).add'' (hi.const_mul _))
  · rw [hg,pr]
    exact h.press
  · rw [hg,sh]
    exact h.shock
  · rw [hg,sl]
    exact h.slip

theorem offset_integral {g : Geometry C E} {f : C → Scalar}
    (t : Test g.zone φ) (h : g.bulkOK φ f) (u : ℝ) :
    g.body φ (fun a x => f a x + u) = g.body φ f + u * g.window φ := by
  simp only [Geometry.body, Geometry.window, mul_sum, ← sum_add_distrib, add_mul]
  refine sum_congr rfl fun a _ => ?_
  have hi := (t.smooth.continuous.integrable_of_hasCompactSupport (μ := volume) t.compact).restrict
    (s := g.cell a)
  rw [integral_add (h a) (hi.const_mul u), integral_const_mul]

theorem overlay_fluid (t : Test p.geo.zone φ) (h : FiniteHeat p φ) (d : Readouts) :
    (p.overlay b c U).eight φ d 2 =
      p.eight φ d 2 + 2 * b^2 * p.geo.window φ := by
  change p.geo.body φ ((p.overlay b c U).visc false) = p.geo.body φ (p.visc false) + _
  have eq : (p.overlay b c U).visc false = fun a x => p.visc false a x + 2 * b^2 := by
    funext a x
    rw [overlay_visc, Hidden.mix_fluid]
  rw [eq, offset_integral t (h.visc false)]

theorem overlay_solid (t : Test p.geo.zone φ) (h : FiniteHeat p φ) (d : Readouts) :
    (p.overlay b c U).eight φ d 3 =
      p.eight φ d 3 + (2 * b^2 + 4 * c^2) * p.geo.window φ := by
  change p.geo.body φ ((p.overlay b c U).visc true) = p.geo.body φ (p.visc true) + _
  have eq : (p.overlay b c U).visc true =
      fun a x => p.visc true a x + (2 * b^2 + 4 * c^2) := by
    funext a x
    rw [overlay_visc, Hidden.mix_solid]
  rw [eq, offset_integral t (h.visc true)]

/-- Even with this much information the individual constituents are hidden. -/
def Flow.snapshot (f : Flow C E I) :=
  (f.sumCurrent Bulk.Field.mass, (fun i => f.sumCurrent (fun q => q.momentum i)),
   f.sumCurrent Bulk.Field.total, f.sumCurrent Bulk.Field.thermal,
   (fun a => f.sumCurrent (fun q => q.column a)),
   (fun j a => f.sumCurrent (fun q => q.evolution j a)))

omit [Fintype C] in
theorem overlay_equal (p : Flow C E I) {d e : ℝ} (h : b^2 + c^2 = d^2 + e^2) :
    (p.overlay b c U).snapshot = (p.overlay d e U).snapshot := by
  have m := Hidden.same U h
  have eq (J : Bulk.Field → Current)
      (hJ : (fun k x => ∑ i, J (Hidden.mix b c U i) k x) =
            (fun k x => ∑ i, J (Hidden.mix d e U i) k x)) :
      (p.overlay b c U).sumCurrent J = (p.overlay d e U).sumCurrent J := by
    funext a k x
    simp only [Flow.sumCurrent, Flow.overlay, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    exact congrArg (_ + ·) (congrFun (congrFun hJ k) x)
  unfold Flow.snapshot
  exact Prod.ext (eq Bulk.Field.mass (congrArg Hidden.Reading.mass m))
    (Prod.ext (funext fun j => eq (fun f => f.momentum j) (congrArg (fun q => q.momentum j) m))
    (Prod.ext (eq Bulk.Field.total (congrArg Hidden.Reading.total m))
    (Prod.ext (eq Bulk.Field.thermal (congrArg Hidden.Reading.thermal m))
    (Prod.ext (funext fun a => eq (fun f => f.column a) (congrArg (fun q => q.column a) m))
      (funext fun i => funext fun a => eq (fun f => f.evolution i a) (congrArg (fun q => q.evolution i a) m))))))

end Kasumi.General
#print axioms Kasumi.General.overlay_finite
#print axioms Kasumi.General.offset_integral
#print axioms Kasumi.General.overlay_fluid
#print axioms Kasumi.General.overlay_solid
#print axioms Kasumi.General.overlay_equal
