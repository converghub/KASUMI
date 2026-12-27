import FiniteWidthEnclosure

/-! A polynomial cutoff test. The trigonometric clearance condition drops out of the final algorithm. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

/-- All three tests can be evaluated over the rationals. -/
def Active (n : ℕ) (r : ℝ) :=
  r≤1 ∧ cap n r ∧ 0≤(threshold n).eval r

def Critical (n : ℕ) (r : ℝ) :=
  0<r ∧ clear n r ∧ (threshold n).eval r=0

theorem clear_small (hn : 1≤n) (h : clear n r) : r≤1 := by
  rw [←gate_last hn]
  rcases hn.eq_or_lt with he|he
  · subst n;exact h
  exact le_trans h (gate_inc he le_rfl).le

theorem clear_cap (hn : 1≤n) (hr : 0<r) (h : clear n r)
    (ht : 0≤(threshold n).eval r) : (n:ℝ)^2*r<4/3 := by
  have hb := ht.trans (bracket hn hr h).2
  have hk := (mul_le_mul_of_nonneg_left h (sq_nonneg (n:ℝ))).trans (gate_bounds hn)
  by_contra! hh
  have hz := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hk)
  have hr₂ := mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg r)
  linarith only [hb,hz,hh,hr₂]

theorem active_iff (hn : 1≤n) (hr : 0<r) :
    Active n r ↔ clear n r ∧ 0≤(threshold n).eval r := by
  refine ⟨fun h => ⟨?_,h.2.2⟩,fun h =>
    ⟨clear_small hn h.1,(clear_cap hn hr h.1 h.2).le,h.2⟩⟩
  rcases hn.eq_or_lt with he|he
  · subst n
    simpa [clear,gate_last (show 1≤1 from le_rfl)] using h.1
  exact cap_clear he h.2.1

theorem active_clear (h : Active n r) (hn : 1≤n) (hr : 0<r) : clear n r :=
  ((active_iff hn hr).mp h).1

theorem safe_active (hn : 1≤n) (hr : 0<r) (h : safe n r) : Active n r := by
  have hc := safe_clear hn h
  exact (active_iff hn hr).mpr ⟨hc,(sub_nonneg.mpr h).trans (bracket hn hr hc).1⟩

theorem active_down (hn : 1≤n) (hx : 0<x) (he : x≤y) (h : Active n y) : Active n x := by
  rcases he.eq_or_lt with hu|hu
  · rwa [hu]
  have hc := active_clear h hn (hx.trans hu)
  exact (active_iff hn hx).mpr ⟨le_trans he hc,h.2.2.trans (falling hn hx hu hc).le⟩

theorem critical_active (h : Critical n r) (hn : 1≤n) : Active n r :=
  (active_iff hn h.1).mpr ⟨h.2.1,h.2.2.ge⟩

theorem active_range (h : Critical n r) (hn : 1≤n) (hx : 0<x) : Active n x ↔ x≤r := by
  refine ⟨fun hx' => ?_,fun he => active_down hn hx he (critical_active h hn)⟩
  by_contra! hh
  have ht := falling hn h.1 hh (active_clear hx' hn hx)
  rw [h.2.2] at ht
  exact (not_le_of_gt ht) hx'.2.2

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.clear_small
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.clear_cap
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.active_iff
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.active_clear
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.safe_active
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.active_down
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.critical_active
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.active_range
