import ImpactPressurePolicy

/-! Exact error criterion for the two endpoint experiment, and a
uniform upper bound with explicit dependence on the interval width. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

def possibleHeat (o : Shot) (L : Load) (k e x y : ℝ) : Set ℝ :=
  {z | ∃ a, Fits o a ∧ |x-signal o L a| ≤ e ∧ |y-swept o L a k| ≤ e ∧ z = a.heat o.d}

def endpoints (o : Shot) (L : Load) {k : ℝ} (hk : 1 ≤ k) (e : ℝ) : Shot.Policy (Interval k) :=
  .measure ⟨1,le_rfl,hk⟩ (fun x => .measure ⟨k,hk,le_rfl⟩
    (fun y => .report (rangeCenter (possibleHeat o L k e x y))))

def separatedHeat (o : Shot) (L : Load) (k e r : ℝ) :=
  ∀ a b, Fits o a → Fits o b → |signal o L b-signal o L a| ≤ 2*e →
    |swept o L b k-swept o L a k| ≤ 2*e → b.heat o.d-a.heat o.d ≤ 2*r

variable {o : Shot} {a b : Fluid} {L : Load} {k e r : ℝ}

lemma shared_sensor {x a b e : ℝ} (ha : |x-a| ≤ e) (hb : |x-b| ≤ e) :
    |b-a| ≤ 2*e := by
  obtain ⟨l,h⟩ := abs_le.mp ha
  obtain ⟨l',h'⟩ := abs_le.mp hb
  rw [abs_le]
  constructor <;> linarith only [l,h,l',h']

lemma sensor_middle {a b e : ℝ} (h : |b-a| ≤ 2*e) :
    |(a+b)/2-a| ≤ e ∧ |(a+b)/2-b| ≤ e := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith only [hl,hr]

theorem endpoint_criterion (hk : 1 ≤ k) :
    Safe o L e r (endpoints o L hk e) ↔ separatedHeat o L k e r := by
  constructor
  · intro h a b ha hb hx hy
    obtain ⟨x₁,x₂⟩ := sensor_middle hx
    obtain ⟨y₁,y₂⟩ := sensor_middle hy
    let x := (signal o L a + signal o L b)/2
    let y := (swept o L a k + swept o L b k)/2
    let z := rangeCenter (possibleHeat o L k e x y)
    have h₁ := h a ha z ⟨x,by change |x-swept o L a 1| ≤ e; rwa [read_one],y,y₁,rfl⟩
    have h₂ := h b hb z ⟨x,by change |x-swept o L b 1| ≤ e; rwa [read_one],y,y₂,rfl⟩
    linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1]
  rintro h a ha z ⟨x,hx,y,hy,rfl⟩
  change |x-swept o L a 1| ≤ e at hx
  rw [read_one] at hx
  apply center_interval (show a.heat o.d ∈ possibleHeat o L k e x y from ⟨a,ha,hx,hy,rfl⟩)
  rintro _ ⟨b,hb,h₁,h₂,rfl⟩ _ ⟨c,hc,h₃,h₄,rfl⟩
  exact h _ _ hb hc (shared_sensor h₁ h₃) (shared_sensor h₂ h₄)

theorem endpoint_guarantee (h : narrow o L) (hk : k ∈ Ioc (1:ℝ) (3/2)) (e : ℝ) :
    Safe o L e (min o.radius (sweepHeat o L*(e/(k-1)))) (endpoints o L hk.1.le e) := by
  apply (endpoint_criterion _).mpr
  intro a b ha hb h₁ h₂
  rw [mul_min_of_nonneg _ _ zero_le_two,le_min_iff]
  have hm := (le_abs_self _).trans (sweep_heat_estimate h hk ha hb h₁ h₂)
  exact ⟨by linarith only [(abs_le.mp (o.minimax.1 a ha)).2,(abs_le.mp (o.minimax.1 b hb)).1],
    hm.trans_eq (by ring)⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.shared_sensor
#print axioms Kasumi.Impact.Echo.sensor_middle
#print axioms Kasumi.Impact.Echo.endpoint_criterion
#print axioms Kasumi.Impact.Echo.endpoint_guarantee
