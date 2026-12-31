import ImpactEntropicPeak
import ImpactEntropicBands

/-! The coordinate interval is x < y ≤ Gx, y < 1. A positive base
pressure includes its upper endpoint. Zero pressure excludes it.
The derivative tests below need just the measured shot. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Set Echo

def edge (o : Shot) := o.G*halfWidth o
def coordinateOf (o : Shot) (a : Fluid) := a.g.γ*halfWidth o
def fluxAt (o : Shot) (y : ℝ) := unitFlux o * secant (halfWidth o) y

variable {o : Shot} {a b : Fluid} {y z : ℝ}

theorem edge_gt (o : Shot) : halfWidth o < edge o :=
  lt_mul_of_one_lt_left (positive o) o.G_gt

theorem edge_formula (o : Shot) : edge o = (o.d/2)/(o.p+o.d/2) := by
  have he : o.G = modulus o / (o.p+o.d/2) := rfl
  rw [edge,he,div_mul_eq_mul_div,width_eq]

theorem edge_le (o : Shot) : edge o ≤ 1 := by
  rw [edge_formula,div_le_one o.mid_pos]
  exact le_add_of_nonneg_left o.pressure

theorem edge_lt (o : Shot) : edge o < 1 ↔ 0 < o.p := by
  rw [edge_formula,div_lt_one o.mid_pos]
  constructor <;> intro h <;> linarith only [h]

theorem width_bound (o : Shot) : halfWidth o < 1 := (edge_gt o).trans_le (edge_le o)

theorem point_bounds (ha : Fits o a) :
    halfWidth o < coordinateOf o a ∧ coordinateOf o a ≤ edge o ∧ coordinateOf o a < 1 :=
  ⟨lt_mul_of_one_lt_left (positive o) a.g.exponent,
    mul_le_mul_of_nonneg_right ha.allowed.2.1 (positive o).le,admissible ha⟩

theorem point_exists (hy : halfWidth o < y) (he : y ≤ edge o) (hs : y < 1) :
    ∃ a, Fits o a ∧ coordinateOf o a = y := by
  have hw := positive o
  have hg : y/halfWidth o ∈ o.allowed := by
    refine ⟨(one_lt_div hw).mpr hy,(div_le_iff₀ hw).mpr he,fun hp => (div_lt_iff₀ hw).mpr ?_⟩
    exact hs.trans_le (le_of_not_gt (fun h => ((edge_lt o).mp h).ne' hp))
  exact ⟨_,Shot.fits hg,div_mul_cancel₀ _ hw.ne'⟩

theorem point_order (o : Shot) (a b : Fluid) :
    coordinateOf o a < coordinateOf o b ↔ a.g.γ < b.g.γ :=
  mul_lt_mul_iff_of_pos_right (positive o)

theorem at_point (ha : Fits o a) : a.production o.d = fluxAt o (coordinateOf o a) := by
  rw [production_formula ha,secant_eq a.g.exponent (positive o)]
  rfl

theorem increasing (hy : halfWidth o < y) (hz : y < z) (hu : z ≤ peak (halfWidth o)) :
    fluxAt o y < fluxAt o z :=
  mul_lt_mul_of_pos_left (rising (positive o) hy hz hu) (unit_positive o)

theorem decreasing (hy : halfWidth o < y) (hp : peak (halfWidth o) ≤ y)
    (hz : y < z) (hs : z < 1) : fluxAt o z < fluxAt o y :=
  mul_lt_mul_of_pos_left (falling (positive o) hy hp hz hs) (unit_positive o)

theorem rising_criterion (o : Shot) :
    edge o ≤ peak (halfWidth o) ↔
      0 < o.p ∧ 0 ≤ intercept (halfWidth o) (edge o) := by
  obtain ⟨_,_,hu,he⟩ := peak_bounds (positive o) (width_bound o)
  constructor
  · intro h
    refine ⟨(edge_lt o).mp (h.trans_lt hu),?_⟩
    rcases h.eq_or_lt with e|e
    · rw [e,he]
    exact (intercept_left (positive o) (edge_gt o) e).le
  rintro ⟨hp,hi⟩
  exact le_of_not_gt (fun h => (not_lt.mpr hi)
    (intercept_right (positive o) (width_bound o) h ((edge_lt o).mpr hp)))

theorem falling_criterion (o : Shot) :
    inflection ≤ halfWidth o ↔ bend (halfWidth o) ≤ 0 := by
  constructor
  · intro h
    rcases h.eq_or_lt with e|e
    · rw [←e,inflection_spec.2]
    exact (bend_right e (width_bound o)).le
  exact fun h => le_of_not_gt (fun e => (not_lt.mpr h) (bend_left (positive o) e))

theorem orders (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ) :
    (0 < o.p → 0 ≤ intercept (halfWidth o) (edge o) → a.production o.d < b.production o.d) ∧
    (bend (halfWidth o) ≤ 0 → b.production o.d < a.production o.d) := by
  have hl := (point_bounds ha).1
  have hr := (point_order o a b).mpr hg
  rw [at_point ha,at_point hb]
  refine ⟨fun hp hi => increasing hl hr
    ((point_bounds hb).2.1.trans ((rising_criterion o).mpr ⟨hp,hi⟩)),fun h => ?_⟩
  exact decreasing hl ((peak_low ((falling_criterion o).mpr h)).trans_le hl.le)
    hr (point_bounds hb).2.2

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.edge_gt
#print axioms Kasumi.Impact.Entropic.edge_formula
#print axioms Kasumi.Impact.Entropic.edge_le
#print axioms Kasumi.Impact.Entropic.edge_lt
#print axioms Kasumi.Impact.Entropic.width_bound
#print axioms Kasumi.Impact.Entropic.point_bounds
#print axioms Kasumi.Impact.Entropic.point_exists
#print axioms Kasumi.Impact.Entropic.point_order
#print axioms Kasumi.Impact.Entropic.at_point
#print axioms Kasumi.Impact.Entropic.increasing
#print axioms Kasumi.Impact.Entropic.decreasing
#print axioms Kasumi.Impact.Entropic.rising_criterion
#print axioms Kasumi.Impact.Entropic.falling_criterion
#print axioms Kasumi.Impact.Entropic.orders
