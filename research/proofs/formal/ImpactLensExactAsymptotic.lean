import ImpactLensExactDesign

/-! The exact row budget converges for every positive width, including the region of nonattainment by finite devices. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


open scoped Topology

def factor (t : Template) (p : ℝ) := max (p+2) ((clearance t : ℝ)+2)/p

theorem design_cost {t : Template} (h : legal t) (p : ℝ) :
    amplification (modes (shape h)) p = factor t p := by
  rw [amplification,shape_peak,factor]

theorem optimum_formula {p : ℝ} (hp : 0 < p) :
    globalFloor p = max (p+2) (2/contrast)/p := by
  rw [globalFloor,dragFloor,mul_comm p contrast,← div_div,
    show 1+2/p = (p+2)/p by field_simp,eq_div_iff hp.ne',max_mul_of_nonneg _ _ hp.le,
    div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne']

theorem full_limit {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n => factor (trial n) p) atTop (𝓝 (globalFloor p)) := by
  rw [optimum_formula hp]
  simpa only [sub_add_cancel] using
    (tendsto_const_nhds (x:=p+2) |>.max (gap_limit.add_const 2) |>.div_const p)

theorem strictly_capped {t : Template} (h : legal t) {p : ℝ} (hp : 0 < p) :
    dragFloor p < factor t p := by
  rw [factor,dragFloor,mul_comm p contrast,← div_div,div_lt_div_iff_of_pos_right hp]
  exact (sub_lt_iff_lt_add.mp (strict_limit h)).trans_le (le_max_right _ _)

theorem attained_iff {t : Template} (h : legal t) {p : ℝ} (hp : 0 < p) :
    factor t p = globalFloor p ↔ (clearance t : ℝ) ≤ p := by
  constructor
  · intro he
    have hd := strictly_capped h hp
    rw [he,globalFloor] at hd
    have hu := (lt_max_iff.mp hd).resolve_right (lt_irrefl _)
    rw [←design_cost h,globalFloor,max_eq_left hu.le] at he
    exact (shape_ceiling h hp).mp he
  intro hl
  rw [←design_cost h,(shape_ceiling h hp).mpr hl,(global_floor_iff hp).mpr
    ((strict_limit h).le.trans hl)]

theorem approximately {p k : ℝ} (hp : 0 < p) (hk : globalFloor p < k) :
    ∀ᶠ n in atTop, legal (trial n) ∧ factor (trial n) p < k :=
  eventually_legal.and ((full_limit hp).eventually_lt_const hk)

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.design_cost
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.optimum_formula
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.full_limit
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.strictly_capped
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.attained_iff
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.approximately
