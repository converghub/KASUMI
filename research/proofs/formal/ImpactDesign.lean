import ImpactResolution

/-! Worst-case experiment design with bounded errors. Each probe measures
the secant modulus at a prescribed rise. There is no independence assumption. -/
noncomputable section
namespace Kasumi.Impact.Shot
open Set

variable (o : Shot)

structure Probe where
  rise : ℝ
  error : ℝ
  positive : 0 < rise
  distinct : rise ≠ o.d
  nonneg : 0 ≤ error

def noise (p : o.Probe) := o.deviation p.rise p.error
def lower (p : o.Probe) (k : ℝ) := max 1 (o.infer p.rise k - o.noise p)
def upper (p : o.Probe) (k : ℝ) := min o.G (o.infer p.rise k + o.noise p)
def estimate (p : o.Probe) (k : ℝ) :=
  (o.closed (o.lower p k) + o.closed (o.upper p k))/2
def uncertainty (p : o.Probe) (k : ℝ) :=
  (o.closed (o.upper p k) - o.closed (o.lower p k))/2
def risk (p : o.Probe) := o.breadth (2 * o.noise p) / 2

variable {o} (p : o.Probe)

theorem noise_nn : 0 ≤ o.noise p :=
  div_nonneg (mul_nonneg (by norm_num) p.nonneg) (abs_nonneg _)

theorem bounds {a : Fluid} (ha : Fits o a) (k : ℝ) :
    |k-a.K p.rise| ≤ p.error ↔ a.g.γ ∈ Icc (o.lower p k) (o.upper p k) := by
  rw [ha.error_iff p.distinct,abs_le,mem_Icc,lower,upper,noise,max_le_iff,le_min_iff]
  constructor
  · rintro ⟨l,r⟩
    exact ⟨⟨ha.allowed.1.le,by linarith only [r]⟩,ha.allowed.2.1,by linarith only [l]⟩
  rintro ⟨⟨_,l⟩,_,r⟩
  constructor <;> linarith only [l,r]

theorem coverage {a : Fluid} (ha : Fits o a) {k : ℝ} (hk : |k-a.K p.rise| ≤ p.error) :
    |o.estimate p k - a.heat o.d| ≤ o.uncertainty p k ∧
    o.uncertainty p k ≤ o.risk p := by
  obtain ⟨hl,hr⟩ := (bounds p ha k).mp hk
  have xl : 1 ≤ o.lower p k := le_max_left _ _
  have xr : o.upper p k ≤ o.G := min_le_left _ _
  have hg := ha.allowed.1
  have l := o.increasing.monotoneOn xl hg.le hl
  have r := o.increasing.monotoneOn hg.le (hg.le.trans hr) hr
  rw [ha.heat,←o.closed_eq hg,estimate,uncertainty,risk]
  constructor
  · rw [abs_le]
    constructor <;> linarith only [l,r]
  refine div_le_div_of_nonneg_right (o.closed_diameter ⟨xl,(hl.trans hr).trans xr⟩
    ⟨(xl.trans hl).trans hr,xr⟩ (hl.trans hr) ?_) (by norm_num)
  have a : o.infer p.rise k - o.noise p ≤ o.lower p k := le_max_right _ _
  have b : o.upper p k ≤ o.infer p.rise k + o.noise p := min_le_right _ _
  linarith only [a,b]

theorem indistinguishable {a b : Fluid} (ha : Fits o a) (hb : Fits o b)
    (he : |b.g.γ-a.g.γ| ≤ 2 * o.noise p) :
    let k := (a.K p.rise+b.K p.rise)/2
    |k-a.K p.rise| ≤ p.error ∧ |k-b.K p.rise| ≤ p.error := by
  intro k
  have mid : o.infer p.rise k = (a.g.γ+b.g.γ)/2 := by
    rw [←ha.infer p.distinct,←hb.infer p.distinct]
    unfold infer k
    ring
  rw [ha.error_iff p.distinct,hb.error_iff p.distinct,mid,abs_le,abs_le]
  rw [abs_le,noise] at he
  obtain ⟨l,r⟩ := he
  constructor <;> constructor <;> linarith only [l,r]

theorem risk_zero (h : p.error = 0) : o.risk p = 0 := by
  simp [risk,noise,deviation,h,width_zero]

theorem futile (h : o.G - 1 ≤ 2*o.noise p) : o.risk p = o.radius := by
  rw [risk,o.saturation h]
  ring

theorem improvement : o.risk p < o.radius ↔ 2*o.noise p < o.G - 1 := by
  constructor
  · intro h
    by_contra! e
    exact h.ne (futile p e)
  intro h
  have hh := o.resolution_strict h h
  rw [o.saturation (le_refl _)] at hh
  rw [risk]
  linarith only [hh]

theorem risk_mono {q : o.Probe} (h : o.noise p ≤ o.noise q) : o.risk p ≤ o.risk q :=
  div_le_div_of_nonneg_right (o.width_mono (by linarith only [h])) (by norm_num)

theorem distance {q : o.Probe} (he : p.error ≤ q.error)
    (hd : |q.rise-o.d| ≤ |p.rise-o.d|) : o.risk p ≤ o.risk q := by
  apply risk_mono
  exact div_le_div₀ (mul_nonneg (by norm_num) q.nonneg) (by linarith only [he])
    (abs_pos.mpr (sub_ne_zero.mpr q.distinct)) hd

end Kasumi.Impact.Shot
#print axioms Kasumi.Impact.Shot.noise_nn
#print axioms Kasumi.Impact.Shot.bounds
#print axioms Kasumi.Impact.Shot.coverage
#print axioms Kasumi.Impact.Shot.indistinguishable
#print axioms Kasumi.Impact.Shot.risk_zero
#print axioms Kasumi.Impact.Shot.futile
#print axioms Kasumi.Impact.Shot.improvement
#print axioms Kasumi.Impact.Shot.risk_mono
#print axioms Kasumi.Impact.Shot.distance
