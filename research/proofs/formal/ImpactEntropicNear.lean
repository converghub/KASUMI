import ImpactEntropicThermometer

/-! Double readings occur arbitrarily near the interior maximum.
Any auxiliary scalar depending continuously on the gas coordinate
at that maximum then has arbitrarily small separation there. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Echo Real Set

variable {o : Shot} {δ ε : ℝ} {a : Fluid}

theorem near_peak (h : ¬ identifies o) (hδ : 0 < δ) :
    ∃ a b : Fluid, Fits o a ∧ Fits o b ∧ a.production o.d = b.production o.d ∧
      coordinateOf o a ∈ Ioo (vertex o-δ) (vertex o) ∧
      coordinateOf o b ∈ Ioo (vertex o) (vertex o+δ) := by
  obtain ⟨hl,hr⟩ := (nonidentifying_iff o).mp h
  let l := max (halfWidth o) (vertex o-δ)
  let r := min (edge o) (vertex o+δ)
  have hx : halfWidth o ≤ l := le_max_left _ _
  have he : r ≤ edge o := min_le_left _ _
  have hu : r ≤ 1 := he.trans (edge_le o)
  have hv := (vertex_bounds o).2.le
  have h₁ : l < vertex o := max_lt hl (sub_lt_self _ hδ)
  have h₂ : vertex o < r := lt_min hr (lt_add_of_pos_right _ hδ)
  have h₃ := closed_rising o ⟨hx,h₁.le⟩ ⟨hl.le,le_rfl⟩ h₁
  have h₄ := closed_falling o ⟨le_rfl,hv⟩ ⟨h₂.le,hu⟩ h₂
  obtain ⟨s,hs,ht⟩ := exists_between (max_lt h₃ h₄)
  have c₁ : ContinuousOn (closed o) (Icc l (vertex o)) :=
    fun _ hz => (closed_continuous (hx.trans hz.1)).continuousWithinAt
  have c₂ : ContinuousOn (closed o) (Icc (vertex o) r) :=
    fun _ hz => (closed_continuous (hl.le.trans hz.1)).continuousWithinAt
  obtain ⟨y,hy,ey⟩ := intermediate_value_Ioo h₁.le c₁
    (show s ∈ Ioo _ _ from ⟨(max_lt_iff.mp hs).1,ht⟩)
  obtain ⟨z,hz,ez⟩ := intermediate_value_Ioo' h₂.le c₂
    (show s ∈ Ioo _ _ from ⟨(max_lt_iff.mp hs).2,ht⟩)
  obtain ⟨a,ha,rfl⟩ := point_exists (hx.trans_lt hy.1) (hy.2.trans hr).le (hy.2.trans_le hv)
  obtain ⟨b,hb,rfl⟩ := point_exists (hl.trans hz.1) (hz.2.le.trans he) (hz.2.trans_le hu)
  rw [closed_at ha] at ey
  rw [closed_at hb] at ez
  exact ⟨a,b,ha,hb,ey.trans ez.symm,
    ⟨(le_max_right _ _).trans_lt hy.1,hy.2⟩,hz.1,hz.2.trans_le (min_le_right _ _)⟩

theorem close_readings (h : ¬ identifies o) (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousAt f (vertex o)) :
    ∃ a b : Fluid, Fits o a ∧ Fits o b ∧ a.g.γ < b.g.γ ∧
      a.production o.d = b.production o.d ∧
      |f (coordinateOf o a)-f (coordinateOf o b)| < 2*ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hf ε hε
  obtain ⟨a,b,ha,hb,he,hy,hz⟩ := near_peak h hδ
  have h₁ : dist (coordinateOf o a) (vertex o) < δ := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [hy.1,hy.2,hδ]
  have h₂ : dist (coordinateOf o b) (vertex o) < δ := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [hz.1,hz.2,hδ]
  refine ⟨a,b,ha,hb,(point_order o a b).mp (hy.2.trans hz.1),he,?_⟩
  rw [←Real.dist_eq,two_mul]
  exact (dist_triangle_right _ _ _).trans_lt (add_lt_add (hd h₁) (hd h₂))

def thermalReading (o : Shot) (y : ℝ) := log o.θ - log o.r + L y

theorem thermal_formula (ha : Fits o a) :
    log (hot o a) = thermalReading o (coordinateOf o a) := by
  have h : log o.r = L (halfWidth o) := by
    rw [(ratios ha).2,L,Real.log_div (by have := positive o; positivity)
      (sub_pos.mpr (width_bound o)).ne']
  rw [hot_log ha,sigma ha,thermalReading,coordinateOf,h]
  ring

theorem thermal_continuous (o : Shot) : ContinuousAt (thermalReading o) (vertex o) :=
  continuousAt_const.add (L_deriv ((positive o).le.trans (vertex_bounds o).1)
    (vertex_bounds o).2).continuousAt

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.near_peak
#print axioms Kasumi.Impact.Entropic.close_readings
#print axioms Kasumi.Impact.Entropic.thermal_formula
#print axioms Kasumi.Impact.Entropic.thermal_continuous
