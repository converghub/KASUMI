import ImpactGaugeClip

/-! Finite families of half-space tests for one calibrated gas. The two
orientations accept equality. Noise acts on readings of the first contact
of separate runs, so every constraint shares the same unknown exponent. -/
noncomputable section
namespace Kasumi.Impact.Gauge
open Set Echo

structure Test where
  load : Load
  x : ℝ
  above : Bool

def meets (o : Shot) (a : Fluid) (t : Test) :=
  if t.above then t.x ≤ (incident o a).star t.load else (incident o a).star t.load ≤ t.x

def orient (above : Bool) (v : ℝ) := if above then v else -v
def score (o : Shot) (t : Test) (g : ℝ) :=
  orient t.above (if t.x ≤ 0 then 1 else margin o t.load t.x g)

def compatible (o : Shot) (tests : List Test) (g : ℝ) :=
  g ∈ o.allowed ∧ ∀ t ∈ tests, 0 ≤ score o t g

def constraints (L : Load) (l r e : ℝ) : List Test :=
  [⟨L,l-e,true⟩,⟨L,r+e,false⟩]

variable {o : Shot} {a : Fluid} {L : Load} {x g l r e p q : ℝ}
variable {t : Test} {tests : List Test} {above : Bool}

theorem meets_iff (ha : Fits o a) (t : Test) : meets o a t ↔ 0 ≤ score o t a.g.γ := by
  rcases t with ⟨L,x,b⟩
  rcases le_or_gt x 0 with h|h
  · have hp := nonpositive_level o L a h
    cases b <;> simp [meets,score,orient,h,hp.le,not_le.mpr hp]
  cases b <;> simp [meets,score,orient,not_le.mpr h,pressure_ge_iff ha L h,pressure_le_iff ha L h]

theorem compatible_iff (o : Shot) (tests : List Test) (g : ℝ) :
    compatible o tests g ↔
      ∃ a, Fits o a ∧ a.g.γ = g ∧ ∀ t ∈ tests, meets o a t := by
  constructor
  · rintro ⟨hg,ht⟩
    exact ⟨o.material g hg,Shot.fits hg,rfl,fun t h => (meets_iff (Shot.fits hg) t).mpr (ht t h)⟩
  · rintro ⟨a,ha,rfl,h⟩
    exact ⟨ha.allowed,fun t ht => (meets_iff ha t).mp (h t ht)⟩

theorem feasible_point (ha : Fits o a) (hx : 0 < x)
    (hb : margin o L x a.g.γ ∈ Icc p q) :
    (if above then 0 ≤ p else q ≤ 0) → meets o a ⟨L,x,above⟩ := by
  cases above
  · exact (clip_decision ha hx hb).2.2.2
  · exact (clip_decision ha hx hb).2.1

theorem feasible_compression (ha : Fits o a) (L : Load) (hx : o.d ≤ x) (b : Bool) :
    meets o a ⟨L,x,b⟩ ↔ 0 ≤ orient b (key o L x a.g.γ) := by
  cases b
  · simpa [meets,orient] using (compression_pressure ha L hx).2.1
  · exact (compression_pressure ha L hx).1

theorem feasible_release (ha : Fits o a) (hx : 0 < x) (hd : x < o.d)
    {m n : ℕ} (hn : n ≠ 0) (he : exponent a.g.γ * (n:ℝ) = (m:ℝ))
    (hz : 0 < releaseTarget o L x a.g.γ)
    (hk : releaseTarget o L x a.g.γ ^ n = ratio o x a.g.γ ^ m) (b : Bool) :
    meets o a ⟨L,x,b⟩ := by
  have h := (exact_release ha L hx hd hn he).mpr ⟨hz,hk⟩
  cases b
  · exact h.le
  · exact h.ge

theorem measurement_iff (o : Shot) (a : Fluid) (L : Load) (l r e : ℝ) :
    (∀ t ∈ constraints L l r e, meets o a t) ↔ (incident o a).star L ∈ Icc (l-e) (r+e) := by
  simp [constraints,meets]

theorem interval_noise (hl : l ≤ r) (he : 0 ≤ e) :
    x ∈ Icc (l-e) (r+e) ↔ ∃ y ∈ Icc l r, |x-y| ≤ e := by
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨max l (x-e),⟨le_max_left _ _,max_le hl (by linarith)⟩,abs_le.mpr ?_⟩
    constructor
    · have h : max l (x-e) ≤ x+e := max_le (by linarith) (by linarith)
      linarith
    · linarith only [le_max_right l (x-e)]
  · rintro ⟨y,⟨hy,hz⟩,h⟩
    rw [abs_le] at h
    constructor <;> linarith

theorem measurement_noise (o : Shot) (a : Fluid) (L : Load) (hl : l ≤ r) (he : 0 ≤ e) :
    (∀ t ∈ constraints L l r e, meets o a t) ↔
      ∃ y ∈ Icc l r, |(incident o a).star L-y| ≤ e :=
  (measurement_iff o a L l r e).trans (interval_noise hl he)

theorem two_gauges (o : Shot) (L R : Load) (x y e g : ℝ) :
    compatible o (constraints L x x e ++ constraints R y y e) g ↔
    ∃ a, Fits o a ∧ a.g.γ = g ∧ |(incident o a).star L-x| ≤ e ∧
      |(incident o a).star R-y| ≤ e := by
  rw [compatible_iff]
  apply exists_congr
  intro a
  rw [List.forall_mem_append,measurement_iff,measurement_iff]
  have h (z w : ℝ) : z ∈ Icc (w-e) (w+e) ↔ |z-w| ≤ e := by
    rw [mem_Icc,abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  rw [h,h]

theorem noisy_pair_cutoff (o : Shot) (L : Load) (a b : Fluid) (e : ℝ) :
    (∃ y, |(incident o a).star L-y| ≤ e ∧ |(incident o b).star L-y| ≤ e) ↔
    |(incident o a).star L-(incident o b).star L| ≤ 2*e := by
  simp only [abs_le]
  constructor
  · rintro ⟨y,h,k⟩
    constructor <;> linarith
  · intro h
    refine ⟨((incident o a).star L+(incident o b).star L)/2,?_,?_⟩ <;> constructor <;> linarith

end Kasumi.Impact.Gauge
#print axioms Kasumi.Impact.Gauge.meets_iff
#print axioms Kasumi.Impact.Gauge.compatible_iff
#print axioms Kasumi.Impact.Gauge.feasible_point
#print axioms Kasumi.Impact.Gauge.feasible_compression
#print axioms Kasumi.Impact.Gauge.feasible_release
#print axioms Kasumi.Impact.Gauge.measurement_iff
#print axioms Kasumi.Impact.Gauge.interval_noise
#print axioms Kasumi.Impact.Gauge.measurement_noise
#print axioms Kasumi.Impact.Gauge.two_gauges
#print axioms Kasumi.Impact.Gauge.noisy_pair_cutoff
