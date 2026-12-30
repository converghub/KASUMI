import ImpactSoftForwardHeat
import ImpactEndpoints

/-! Translate any linear pressure contrast bound into a heat risk through
the exact prior modulus. The zero-contrast case has the full prior width,
including when sensor errors vanish. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

def echoWidth (o : Shot) (c e : ℝ) := if c = 0 then o.G-1 else 2*e/c
def echoRisk (o : Shot) (c e : ℝ) := o.breadth (echoWidth o c e) / 2

variable {o : Shot} {c e r : ℝ}

theorem echo_width_nonneg (o : Shot) (hc : 0 ≤ c) (he : 0 ≤ e) :
    0 ≤ echoWidth o c e := by
  unfold echoWidth
  split
  · exact sub_nonneg.mpr o.G_gt.le
  exact div_nonneg (mul_nonneg zero_le_two he) hc

theorem echo_width_iff (hc : 0 ≤ c) (he : 0 ≤ e)
    {x y : ℝ} (hx : x ∈ o.allowed) (hy : y ∈ o.allowed) :
    |y-x| ≤ echoWidth o c e ↔ c * |y-x| ≤ 2*e := by
  rcases hc.eq_or_lt with h|h
  · rw [←h,echoWidth,if_pos rfl,zero_mul]
    refine iff_of_true (abs_le.mpr ?_) (mul_nonneg zero_le_two he)
    constructor <;> linarith only [hx.1,hx.2.1,hy.1,hy.2.1]
  rw [echoWidth,if_neg h.ne',le_div_iff₀' h]

theorem echo_resolution (hc : 0 ≤ c) (he : 0 ≤ e) :
    (∀ a b, Fits o a → Fits o b → c * |b.g.γ-a.g.γ| ≤ 2*e →
      |b.heat o.d-a.heat o.d| ≤ 2*r) ↔ echoRisk o c e ≤ r := by
  rw [echoRisk,div_le_iff₀' zero_lt_two,←o.exact_resolution (echo_width_nonneg o hc he)]
  constructor
  · intro h x hx y hy hw
    have ha := Shot.fits hx
    have hb := Shot.fits hy
    have hu := h _ _ ha hb ((echo_width_iff hc he hx hy).mp hw)
    rw [ha.heat,hb.heat] at hu
    exact hu
  intro h a b ha hb hg
  rw [ha.heat,hb.heat]
  exact h _ ha.allowed _ hb.allowed ((echo_width_iff hc he ha.allowed hb.allowed).mpr hg)

theorem echo_risk_full (o : Shot) (hc : 0 ≤ c) (he : 0 ≤ e) :
    echoRisk o c e = o.radius ↔ c * (o.G-1) ≤ 2*e := by
  have h : o.G-1 ≤ echoWidth o c e ↔ c * (o.G-1) ≤ 2*e := by
    rcases hc.eq_or_lt with h|h
    · rw [←h,echoWidth,if_pos rfl,zero_mul]
      exact iff_of_true le_rfl (mul_nonneg zero_le_two he)
    rw [echoWidth,if_neg h.ne',le_div_iff₀' h]
  rw [←h,echoRisk,div_eq_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm o.radius]
  refine ⟨fun heq => le_of_not_gt (fun hl => ?_),o.saturation⟩
  have hm := o.resolution_strict hl hl
  rw [heq,o.saturation le_rfl] at hm
  exact (lt_irrefl _ hm)

def echoCandidates (o : Shot) (R : Fluid) (L : Load) (e x y : ℝ) : Set ℝ :=
  {z | ∃ a, Fits o a ∧ |x-signal o R.load a| ≤ e ∧ |y-read o a R L| ≤ e ∧ z = a.heat o.d}

def echoCenter (o : Shot) (R : Fluid) (L : Load) (e x y : ℝ) :=
  rangeCenter (echoCandidates o R L e x y)

def echoSafe (o : Shot) (R : Fluid) (L : Load) (e r : ℝ) (F : ℝ → ℝ → ℝ) :=
  ∀ a, Fits o a → ∀ x y, |x-signal o R.load a| ≤ e → |y-read o a R L| ≤ e →
    |F x y - a.heat o.d| ≤ r

variable {R a b : Fluid} {L : Load} {F : ℝ → ℝ → ℝ}

theorem echo_pair (h : echoSafe o R L e r F) (ha : Fits o a) (hb : Fits o b)
    (hx : |signal o R.load b-signal o R.load a| ≤ 2*e)
    (hy : |read o b R L-read o a R L| ≤ 2*e) :
    |b.heat o.d-a.heat o.d| ≤ 2*r := by
  obtain ⟨hx₁,hx₂⟩ := sensor_middle hx
  obtain ⟨hy₁,hy₂⟩ := sensor_middle hy
  obtain ⟨hl,hu⟩ := abs_le.mp (h a ha _ _ hx₁ hy₁)
  obtain ⟨hl',hu'⟩ := abs_le.mp (h b hb _ _ hx₂ hy₂)
  rw [abs_le]
  constructor <;> linarith only [hl,hu,hl',hu']

theorem echo_center_iff :
    echoSafe o R L e r (echoCenter o R L e) ↔
      ∀ a b, Fits o a → Fits o b → |signal o R.load b-signal o R.load a| ≤ 2*e →
        |read o b R L-read o a R L| ≤ 2*e → |b.heat o.d-a.heat o.d| ≤ 2*r := by
  refine ⟨fun h _ _ => echo_pair h,?_⟩
  intro h a ha x y hx hy
  apply center_interval (show a.heat o.d ∈ echoCandidates o R L e x y from ⟨a,ha,hx,hy,rfl⟩)
  rintro _ ⟨b,hb,h₁,h₂,rfl⟩ _ ⟨d,hd,h₃,h₄,rfl⟩
  exact (le_abs_self _).trans (h _ _ hb hd (shared_sensor h₁ h₃) (shared_sensor h₂ h₄))

theorem echo_center_optimal (h : echoSafe o R L e r F) :
    echoSafe o R L e r (echoCenter o R L e) :=
  echo_center_iff.mpr (fun _ _ => echo_pair h)

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.echo_width_nonneg
#print axioms Kasumi.Impact.Echo.echo_width_iff
#print axioms Kasumi.Impact.Echo.echo_resolution
#print axioms Kasumi.Impact.Echo.echo_risk_full
#print axioms Kasumi.Impact.Echo.echo_pair
#print axioms Kasumi.Impact.Echo.echo_center_iff
#print axioms Kasumi.Impact.Echo.echo_center_optimal
