import ImpactQuadratic
import ImpactStiffHeat
import ImpactStiffGrowth

/-! Measurements centred at a fold. Sensor tolerances are deterministic,
not independent random errors. Both interface pressures can be given to
the estimator. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Real Set

def heatSlope (o : Shot) := o.factor * Shape.L o.r

def compatible (o : Shot) (R : Fluid) (L : Load) (a b : Fluid) (e : ℝ) :=
  Fits o b ∧ |signal o R.load b-signal o R.load a| ≤ e ∧
    |relay o R L b-relay o R L a| ≤ e

def honest (o : Shot) (R : Fluid) (L : Load) (a : Fluid) (e y r : ℝ) :=
  ∀ b, compatible o R L a b e → |b.heat o.d-y| ≤ r

theorem heatSlope_pos (o : Shot) : 0 < heatSlope o :=
  mul_pos o.factor_pos (Shape.L_pos o.r_gt)

variable {o : Shot} {a b R : Fluid} (L : Load) (ha : Fits o a)
  (hs : signal o R.load a = critical ha)

theorem heat_gap_lower (ha : Fits o a) (hb : Fits o b) (h : b.g.γ < a.g.γ) :
    heatSlope o * (a.g.γ-b.g.γ) < a.heat o.d - b.heat o.d := by
  rw [ha.heat,hb.heat,Shot.loss,Shot.loss,←mul_sub,heatSlope,mul_assoc]
  exact mul_lt_mul_of_pos_left ((lt_div_iff₀ (sub_pos.mpr h)).mp
    (Shape.slope_strict o.r_gt b.g.exponent h)) o.factor_pos

include ha hs

theorem fold_both :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ b, Fits o b → |b.g.γ-a.g.γ| < δ →
      compatible o R L a b (C * (b.g.γ-a.g.γ)^2) := by
  obtain ⟨C,δ,hC,hδ,h⟩ := fold_order ha hs
  let B := stiffGain R L o.d o.rise.le
  have hB : 0 < B := stiff_gain_pos R L _
  have h₀ := (at_fold ha hs).1
  refine ⟨max C (B*C),δ,hC.trans_le (le_max_left _ _),hδ,fun b hb hg => ?_⟩
  obtain ⟨hl,hu⟩ := h b hb hg
  have he : |signal o R.load b-signal o R.load a| ≤ C * (b.g.γ-a.g.γ)^2 := by
    rwa [abs_of_nonneg ((mul_nonneg (gain_pos h₀).le (sq_nonneg _)).trans hl)]
  have hq := stiff_transfer_forward (i := (incident o b).transmit R)
    (j := (incident o a).transmit R) L rfl (soft_rise hb h₀).le (soft_rise ha h₀).le
  refine ⟨hb,he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),?_⟩
  refine (hq.trans (mul_le_mul_of_nonneg_left he hB.le)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

theorem upper_at_fold (e : ℝ) :
    honest o R L a e (a.heat o.d) (stiffThermal o / √(softGain o R.load) * √e) := by
  intro b hb
  have h := (inverse_at_fold ha hb.1 hs (by linarith only [(abs_le.mp hb.2.1).2] :
    signal o R.load b ≤ signal o R.load a + e)).2
  have he := (abs_nonneg _).trans hb.2.1
  refine (h.trans (stiff_breadth o (Real.sqrt_nonneg _))).trans_eq ?_
  rw [Real.sqrt_div he]
  ring

theorem sharp_at_fold :
    ∃ c C ε : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε ∧ ∀ e ∈ Ioo 0 ε,
      honest o R L a e (a.heat o.d) (C*√e) ∧
      ∀ y r, honest o R L a e y r → c*√e < r := by
  obtain ⟨A,δ,hA,hδ,h⟩ := fold_both L ha hs
  let m := min δ (a.g.γ-1)
  have hm : 0 < m := lt_min hδ (sub_pos.mpr a.g.exponent)
  have hA' := Real.sqrt_pos.mpr hA
  have hp := heatSlope_pos o
  have hu := gain_pos (at_fold ha hs).1
  refine ⟨heatSlope o/(2*√A),stiffThermal o/√(softGain o R.load),A*m^2,
    div_pos hp (mul_pos zero_lt_two hA'),div_pos (stiff_thermal_pos o) (Real.sqrt_pos.mpr hu),
    mul_pos hA (sq_pos_of_pos hm),fun e he => ⟨upper_at_fold L ha hs e,?_⟩⟩
  intro y r hr
  let t := √(e/A)
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos he.1 hA)
  have ts : t^2 = e/A := Real.sq_sqrt (div_pos he.1 hA).le
  have hl : t < m := by
    rw [←sq_lt_sq₀ ht.le hm.le,ts,div_lt_iff₀ hA,mul_comm]
    exact he.2
  have hk : a.g.γ - t ∈ o.allowed := o.open_allowed
    ⟨by linarith only [hl.trans_le (min_le_right δ (a.g.γ-1))],
      (sub_lt_self _ ht).trans_le ha.allowed.2.1⟩
  let b := o.material _ hk
  have hb : Fits o b := Shot.fits hk
  have eqn : b.g.γ = a.g.γ - t := rfl
  have e₁ : b.g.γ-a.g.γ = -t := by rw [eqn]; ring
  have e₂ : a.g.γ-b.g.γ = t := by rw [eqn]; ring
  have hx : |b.g.γ-a.g.γ| < δ := by
    rw [e₁,abs_neg,abs_of_pos ht]
    exact hl.trans_le (min_le_left _ _)
  have q := h b hb hx
  rw [e₁,neg_sq,ts,mul_div_cancel₀ _ hA.ne'] at q
  have p₁ := hr a ⟨ha,by simpa using he.1.le,by simpa using he.1.le⟩
  have p₂ := hr b q
  have p₃ := heat_gap_lower ha hb (eqn.trans_lt (sub_lt_self _ ht))
  rw [e₂] at p₃
  have k : heatSlope o/(2*√A)*√e = heatSlope o*t/2 := by
    unfold t
    rw [Real.sqrt_div he.1.le]
    ring
  rw [k]
  linarith only [p₃,(abs_le.mp p₁).2,(abs_le.mp p₂).1]

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.heatSlope_pos
#print axioms Kasumi.Impact.Echo.heat_gap_lower
#print axioms Kasumi.Impact.Echo.fold_both
#print axioms Kasumi.Impact.Echo.upper_at_fold
#print axioms Kasumi.Impact.Echo.sharp_at_fold
