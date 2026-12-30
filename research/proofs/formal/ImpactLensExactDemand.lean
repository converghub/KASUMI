import ImpactLensExactWeight
import ImpactLensExactAsymptotic

/-! Price of a known solver gain. The rational template cost converges to the sharp floor for every positive width, even for noncontractive lifting. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open scoped Topology

def demand (p g : ℝ) := max (globalFloor p) (g*dragFloor p)
def aperture (p g : ℝ) := (p+2)/g-2
def charged (t : Template) (p : ℝ) := massCost (embed (geometry t)) 0 1/p
def price (t : Template) (p g : ℝ) := max (factor t p) (g*charged t p)

variable {p g : ℝ} {t : Template}

theorem demand_pos (hp : 0 < p) (g : ℝ) : 0 < demand p g :=
  (drag_floor_pos hp).trans_le ((le_max_right _ _).trans (le_max_left _ _))

theorem demand_eq (hp : 0 < p) (hg : 1 ≤ g) :
    demand p g = max (1+2/p) (g*dragFloor p) := by
  rw [demand,globalFloor,max_assoc,max_eq_right (le_mul_of_one_le_left (drag_floor_pos hp).le hg)]

theorem threshold_shift (hp : 0 < p) (hg : 0 < g) :
    g*dragFloor p < 1+2/p ↔ 2/contrast-2 < aperture p g := by
  rw [dragFloor,mul_comm p contrast,←div_div,←mul_div_assoc,aperture,
    show 1+2/p = (p+2)/p by field_simp,div_lt_div_iff_of_pos_right hp,
    sub_lt_sub_iff_right,lt_div_iff₀' hg]

theorem charged_strict (h : legal t) (hp : 0 < p) : dragFloor p < charged t p := by
  rw [dragFloor,mul_comm p contrast,←div_div,charged,←shape_modes h,
    div_lt_div_iff_of_pos_right hp]
  exact strict_cost (shape h) (shape_det h)

theorem charged_cap (h : legal t) (hp : 0 < p) :
    charged t p ≤ ((clearance t : ℝ)+2)/p := by
  rw [charged,←shape_modes h,←shape_peak h,div_le_div_iff_of_pos_right hp]
  exact (threshold _ _).mp le_rfl _ (by decide)

theorem priced (h : legal t) (hp : 0 < p) (hg : 1 ≤ g)
    (fit : (clearance t : ℝ) ≤ aperture p g) :
    price t p g = demand p g := by
  have hg' := zero_lt_one.trans_le hg
  have ha : aperture p g ≤ p := by
    rw [aperture,sub_le_iff_le_add]
    exact div_le_self (by positivity) hg
  have hk := (threshold_shift hp hg').mpr ((strict_limit h).trans_le fit)
  rw [price,demand_eq hp hg,max_eq_left hk.le,←design_cost h,
    (shape_ceiling h hp).mpr (fit.trans ha),max_eq_left_iff]
  refine (mul_le_mul_of_nonneg_left (charged_cap h hp) hg'.le).trans ?_
  rw [←mul_div_assoc,show 1+2/p = (p+2)/p by field_simp,
    div_le_div_iff_of_pos_right hp,←le_div_iff₀' hg',←le_sub_iff_add_le]
  exact fit

theorem charged_limit (p : ℝ) :
    Tendsto (fun n => charged (trial n) p) atTop (𝓝 (dragFloor p)) := by
  have hm : massCost limitMatrix 0 1 = 2/contrast := by
    rw [limiting_cost 1 (by decide)]
    simp [rowCost,dragFloor]
  rw [dragFloor,mul_comm p contrast,←div_div,←hm]
  simpa only [param,charged] using (cost_limit 1).div_const p

theorem price_limit (hp : 0 < p) (g : ℝ) :
    Tendsto (fun n => price (trial n) p g) atTop (𝓝 (demand p g)) :=
  (full_limit hp).max ((charged_limit p).const_mul g)

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.demand_pos
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.demand_eq
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.threshold_shift
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.charged_strict
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.charged_cap
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.priced
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.charged_limit
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.price_limit
