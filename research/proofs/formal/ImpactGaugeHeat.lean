import ImpactGaugeRestrict

/-! The recovered quantity here is the incident contribution alone.
For a closed outer cover the midpoint and radius are safe. For an exact
nonempty algebraic inverse the same construction on the unrounded hull
is minimax, including when either physical endpoint is excluded. -/
noncomputable section
namespace Kasumi.Impact.Gauge
open Set Echo

def total (o : Shot) (lead g : ℝ) := (4*lead)*o.closed g
def midpoint (l r : ℝ) := (l+r)/2
def radius (l r : ℝ) := (r-l)/2

variable {o : Shot} {a : Fluid} {g l r c e lead : ℝ} {tests : List Test}
variable {available : Test → Bool} {bs : List Cell}

theorem total_eq (ha : Fits o a) (lead : ℝ) :
    total o lead a.g.γ = 4*lead*a.heat o.d := by
  rw [total,o.closed_eq a.g.exponent,ha.heat]

theorem total_mono (o : Shot) (ht : 0 ≤ lead) : MonotoneOn (total o lead) (Ici 1) :=
  fun _ ha _ hb h => mul_le_mul_of_nonneg_left (o.increasing.monotoneOn ha hb h)
    (mul_nonneg (by norm_num) ht)

theorem total_continuous (o : Shot) (lead : ℝ) : ContinuousOn (total o lead) (Ici 1) :=
  continuousOn_const.mul o.continuous_closed

theorem center_interval (hg : g ∈ Icc l r) :
    |g-midpoint l r| ≤ radius l r := by
  unfold midpoint radius
  rw [abs_le]
  constructor <;> linarith only [hg.1,hg.2]

theorem heat_band (ha : Fits o a) (ht : 0 ≤ lead) (hl : 1 ≤ l) (hg : a.g.γ ∈ Icc l r) :
    4*lead*a.heat o.d ∈ Icc (total o lead l) (total o lead r) := by
  rw [←total_eq ha]
  exact ⟨total_mono o ht hl a.g.exponent.le hg.1,
    total_mono o ht a.g.exponent.le (a.g.exponent.le.trans hg.2) hg.2⟩

theorem recovery (ha : Fits o a) (ht : 0 ≤ lead) (hc : covers bs a.g.γ)
    (h : ∀ b ∈ bs, 1 ≤ b.lo ∧ l ≤ total o lead b.lo ∧ total o lead b.hi ≤ r) :
    4*lead*a.heat o.d ∈ Icc l r ∧ |4*lead*a.heat o.d-midpoint l r| ≤ radius l r := by
  obtain ⟨b,hb,hm⟩ := hc
  obtain ⟨h₁,h₂,h₃⟩ := h b hb
  have he := heat_band ha ht h₁ hm
  have hg : 4*lead*a.heat o.d ∈ Icc l r := ⟨h₂.trans he.1,he.2.trans h₃⟩
  exact ⟨hg,center_interval hg⟩

def Safe (o : Shot) (tests : List Test) (lead c e : ℝ) :=
  ∀ a, Fits o a → (∀ t ∈ tests, meets o a t) → |4*lead*a.heat o.d-c| ≤ e

theorem safe_iff (o : Shot) (tests : List Test) (lead c e : ℝ) :
    Safe o tests lead c e ↔ ∀ g, compatible o tests g → |total o lead g-c| ≤ e := by
  constructor
  · intro h g hg
    obtain ⟨a,ha,rfl,hm⟩ := (compatible_iff o tests g).mp hg
    rw [total_eq ha]
    exact h a ha hm
  · intro h a ha hm
    rw [←total_eq ha]
    exact h _ ((compatible_iff o tests _).mpr ⟨a,ha,rfl,hm⟩)

theorem safe_endpoints (hl : 1 ≤ l) (hr : r ≤ o.G)
    (hm : ∃ g ∈ o.allowed, g ∈ Icc l r)
    (h : ∀ g ∈ o.allowed, g ∈ Icc l r → |total o lead g-c| ≤ e) :
    c-e ≤ total o lead l ∧ total o lead r ≤ c+e := by
  obtain ⟨g,hg,h₁,h₂⟩ := hm
  rcases (h₁.trans h₂).eq_or_lt with he|he
  · have k := h g hg ⟨h₁,h₂⟩
    rw [abs_le,le_antisymm (h₂.trans he.ge) h₁] at k
    rw [←he]
    constructor <;> linarith only [k]
  · have hi (z : ℝ) (hz : z ∈ Ioo l r) : |total o lead z-c| ≤ e :=
      h z (o.open_allowed ⟨hl.trans_lt hz.1,hz.2.trans_le hr⟩) ⟨hz.1.le,hz.2.le⟩
    have hc : ContinuousOn (fun z => |total o lead z-c|) (closure (Ioo l r)) := by
      rw [closure_Ioo he.ne]
      exact (((total_continuous o lead).mono
        (fun _ hz => hl.trans hz.1)).sub continuousOn_const).abs
    have hb := le_on_closure (f := fun z => |total o lead z-c|) (g := fun _ => e)
      hi hc continuousOn_const
    rw [closure_Ioo he.ne] at hb
    have hn := abs_le.mp (hb (left_mem_Icc.mpr he.le))
    have hp := abs_le.mp (hb (right_mem_Icc.mpr he.le))
    constructor <;> linarith only [hn,hp]

theorem algebraic_safe (ht : 0 ≤ lead) (hp : (reduceTests o available tests).pending = [])
    (hw : live o (reduceTests o available tests)) :
    let w := reduceTests o available tests
    Safe o tests lead c e ↔
      c-e ≤ total o lead (value w.lo) ∧ total o lead (value w.hi) ≤ c+e := by
  intro w
  have hb := reduce_bounded o available tests
  rw [safe_iff]
  constructor
  · intro h
    apply safe_endpoints hb.1 hb.2 ((live_iff o available tests).mp hw)
    intro g hg hi
    apply h g
    rw [reduce_tests o available tests g]
    exact ⟨hg,hi,by simp [hp]⟩
  · rintro ⟨hl,hr⟩ g hg
    have hi := ((reduce_tests o available tests g).mp hg).2.1
    have hn := total_mono o ht hb.1 hg.1.1.le hi.1
    have hu := total_mono o ht hg.1.1.le (hg.1.1.le.trans hi.2) hi.2
    rw [abs_le]
    exact ⟨by linarith only [hl,hn],by linarith only [hr,hu]⟩

theorem algebraic_minimax (ht : 0 ≤ lead) (hp : (reduceTests o available tests).pending = [])
    (hw : live o (reduceTests o available tests)) :
    let w := reduceTests o available tests
    let u := total o lead (value w.lo)
    let v := total o lead (value w.hi)
    Safe o tests lead (midpoint u v) (radius u v) ∧
      ∀ c e, Safe o tests lead c e → radius u v ≤ e ∧ (e = radius u v → c = midpoint u v) := by
  intro w u v
  have h (c e : ℝ) : Safe o tests lead c e ↔ c-e ≤ u ∧ v ≤ c+e :=
    algebraic_safe ht hp hw
  unfold midpoint radius
  constructor
  · apply (h _ _).mpr
    constructor <;> linarith
  · intro c e hsafe
    obtain ⟨hl,hr⟩ := (h c e).mp hsafe
    exact ⟨by linarith,fun he => by linarith⟩

end Kasumi.Impact.Gauge
#print axioms Kasumi.Impact.Gauge.total_eq
#print axioms Kasumi.Impact.Gauge.total_mono
#print axioms Kasumi.Impact.Gauge.total_continuous
#print axioms Kasumi.Impact.Gauge.center_interval
#print axioms Kasumi.Impact.Gauge.heat_band
#print axioms Kasumi.Impact.Gauge.recovery
#print axioms Kasumi.Impact.Gauge.safe_iff
#print axioms Kasumi.Impact.Gauge.safe_endpoints
#print axioms Kasumi.Impact.Gauge.algebraic_safe
#print axioms Kasumi.Impact.Gauge.algebraic_minimax
