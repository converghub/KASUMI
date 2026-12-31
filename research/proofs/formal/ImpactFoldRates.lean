import ImpactResolutionLaw

/-! Local experiment at the stationary gas. A single estimator can
attain the smaller scale on central readings while remaining valid
globally. The lower bound allows all settings simultaneously. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set Real

def localRate (k e : ℝ) := min (Real.sqrt e) (e/(k-1))
def centerPrice (o : Shot) (L : Load) :=
  max (stiffThermal o / Real.sqrt (softGain o L)) (sweepHeat o L)

def nearby (o : Shot) (L : Load) (c b : Fluid) (k e : ℝ) :=
  Fits o b ∧ ∀ u ∈ Icc (1:ℝ) k, |swept o L b u-swept o L c u| ≤ e

def centralSafe (o : Shot) (L : Load) (c : Fluid) (k e y r : ℝ) :=
  ∀ b, nearby o L c b k e → |y-b.heat o.d| ≤ r

def centralReport (o : Shot) (L : Load) (c : Fluid) (k e : ℝ) :=
  rangeCenter (possibleHeat o L k e (signal o L c) (swept o L c k))

variable {o : Shot} {a b c : Fluid} {L : Load} {k e : ℝ}
  (hc : Fits o c) (hs : signal o L c = critical hc) (hk : k ∈ Ioc (1:ℝ) (3/2))
  (he : 0 < e)

include hk he in
theorem local_rate_pos : 0 < localRate k e :=
  lt_min (Real.sqrt_pos.mpr he) (div_pos he (sub_pos.mpr hk.1))

include hc hs in
theorem center_price_pos : 0 < centerPrice o L :=
  (sweep_heat_pos (fold_narrow hc hs)).trans_le (le_max_right _ _)

include hc hs hk he

theorem center_bound (hb : Fits o b) (hx : |signal o L c-signal o L b| ≤ e)
    (hy : |swept o L c k-swept o L b k| ≤ e) :
    |c.heat o.d-b.heat o.d| ≤ centerPrice o L * localRate k e := by
  have hv := inverse_at_fold hc hb hs (by linarith only [(abs_le.mp hx).1] :
    signal o L b ≤ signal o L c + e)
  have hu := hv.2.trans (stiff_breadth o (Real.sqrt_nonneg _))
  rw [Real.sqrt_div he.le] at hu
  have hl := sweep_heat_estimate (fold_narrow hc hs) hk hb hc hx hy
  rw [localRate,mul_min_of_nonneg _ _ (center_price_pos hc hs).le,le_min_iff]
  constructor
  · rw [abs_sub_comm]
    refine hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_max_left (stiffThermal o / Real.sqrt (softGain o L)) (sweepHeat o L))
        (Real.sqrt_nonneg e)))
    exact le_of_eq (by ring)
  exact hl.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_pos he (sub_pos.mpr hk.1)).le)

theorem center_upper :
    centralSafe o L c k e (centralReport o L c k e) (centerPrice o L * localRate k e) := by
  rintro b ⟨hb,hu⟩
  have h₁ := hu 1 ⟨le_rfl,hk.1.le⟩
  have h₂ := hu k ⟨hk.1.le,le_rfl⟩
  rw [read_one,read_one,abs_sub_comm] at h₁
  rw [abs_sub_comm] at h₂
  apply center_interval (show b.heat o.d ∈ possibleHeat o L k e (signal o L c) (swept o L c k)
    from ⟨b,hb,h₁,h₂,rfl⟩)
  rintro _ ⟨a,ha,ha₁,ha₂,rfl⟩ _ ⟨d,hd,hd₁,hd₂,rfl⟩
  have h₃ := (abs_le.mp (center_bound hc hs hk he ha ha₁ ha₂)).2
  have h₄ := (abs_le.mp (center_bound hc hs hk he hd hd₁ hd₂)).1
  linarith only [h₃,h₄]

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.local_rate_pos
#print axioms Kasumi.Impact.Echo.center_price_pos
#print axioms Kasumi.Impact.Echo.center_bound
#print axioms Kasumi.Impact.Echo.center_upper
