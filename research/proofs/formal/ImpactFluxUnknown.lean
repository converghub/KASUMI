import ImpactFluxWindow

/-! Unknown relative Mach. Check the exact open range before rounding, then any proposed measurement and inverse bracket. -/
namespace Kasumi.Impact.CubicFlux.Certificate
open Set


inductive Observation where
  | unchecked
  | compatible (heat : ℚ) (window : Window)
  | excluded (heat : ℚ)

def observed (s : Source) : Observation → Bool
  | .unchecked => true
  | .excluded q => decide (q ≤ s.B ∨ 3*s.B ≤ q)
  | .compatible q f => decide (s.B < q ∧ q < 3*s.B) && bounds s q f

def prediction (s : Source) (a : Fluid) : Observation → Prop
  | .unchecked => True
  | .excluded q => ∀ p, data a s.u p → p.1.heat p.2 ≠ q
  | .compatible q f =>
      (∃! p, data a s.u p ∧ p.1.heat p.2 = q) ∧
      ∀ p, data a s.u p → p.1.heat p.2 = q → covers f (mach p)

variable {s : Source} {a : Fluid}

theorem prediction_valid (hs : checked s) (ha : agrees s a) {obs : Observation}
    (h : observed s obs) : prediction s a obs := by
  have ht := calibration hs
  have hx := ht.2.2.2 a ha
  cases obs with
  | unchecked => trivial
  | excluded q =>
    rw [observed,decide_eq_true_eq] at h
    rintro ⟨b,d⟩ hp he
    have hw := in_range a hp
    change b.heat d = (q:ℝ) at he
    rw [hx,he] at hw
    rcases h with h|h
    · exact (not_le.mpr hw.1) (by exact_mod_cast h)
    exact (not_le.mpr hw.2) (by exact_mod_cast h)
  | compatible q f =>
    rw [observed,Bool.and_eq_true,decide_eq_true_eq] at h
    constructor
    · rw [inverse a ht.2.1,hx]
      exact ⟨by exact_mod_cast h.1.1,by exact_mod_cast h.1.2⟩
    rintro ⟨b,d⟩ hp he
    exact inverse_cover hs h.2 (supersonic a hp) ((specimen hs ha hp).symm.trans he)

structure Free where
  hL : ℚ
  hU : ℚ
  center : ℚ
  radius : ℚ
  obs : Observation

theorem rounded {l u : ℚ} (hl : l ≤ s.B) (hu : 3*s.B ≤ u) (hs : checked s)
    (ha : agrees s a) {p : Fluid × ℝ} (h : data a s.u p) :
    p.1.heat p.2 ∈ Ioo (l:ℝ) u := by
  rcases p with ⟨b,d⟩
  have ht := in_range a h
  rw [(calibration hs).2.2.2 a ha] at ht
  exact ⟨lt_of_le_of_lt (by exact_mod_cast hl) ht.1,ht.2.trans_le (by exact_mod_cast hu)⟩

end Kasumi.Impact.CubicFlux.Certificate
#print axioms Kasumi.Impact.CubicFlux.Certificate.prediction_valid
#print axioms Kasumi.Impact.CubicFlux.Certificate.rounded
