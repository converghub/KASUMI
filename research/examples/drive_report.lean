import drive_pressure_fit
import drive_motion

/-! WP 49. Physical estimates and finite error brackets on a spatial window. -/
noncomputable section

namespace Kasumi.Drive.Pressure
open General Coupled Set MeasureTheory
open Validation.Moving
open scoped ENNReal

variable (B : Rect) (l r : ℝ) {n : ℕ} {t M L H z m : ℝ}

/-- Inner and outer brackets. The strength 1 is permitted as a limiting endpoint only. -/
structure Envelopes (L H a b c d : ℝ) : Prop where
  sonic : 1 ≤ a
  lo : a ≤ L
  left : L ≤ b
  ordered : b ≤ c
  right : c ≤ H
  hi : H ≤ d

theorem nested (hn : 1 ≤ n) (M : ℝ) (ht : 0 ≤ t)
    {a b c d : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    discrepancy B l r n M t b c ≤ discrepancy B l r n M t a d := by
  have h₀ := discrepancy_split B l r hn M ht ha hab hbc
  have h₁ := discrepancy_split B l r hn M ht ha (hab.trans hbc) hcd
  exact (le_add_of_nonneg_left (discrepancy_nonneg B l r n M t a b)).trans
    (h₀.trans ((le_add_of_nonneg_right
      (discrepancy_nonneg B l r n M t c d)).trans h₁))

variable {a b c d : ℝ}

def floorCost (n : ℕ) (M t b c z : ℝ) :=
  max (radiusPower B l r n M t b c)
    (min (discrepancy B l r n M t b z) (discrepancy B l r n M t z c))

def ceilCost (n : ℕ) (M t a d z : ℝ) :=
  max (discrepancy B l r n M t a z) (discrepancy B l r n M t z d)

theorem radius_bracket (hn : 1 ≤ n) (M : ℝ) (ht : 0 ≤ t) (h : Envelopes L H a b c d) :
    radiusPower B l r n M t L H ∈ Icc (radiusPower B l r n M t b c)
      (radiusPower B l r n M t a d) := by
  have hx := h.sonic.trans h.lo
  have ho := h.left.trans (h.ordered.trans h.right)
  exact ⟨mul_le_mul_of_nonneg_left
      (nested B l r hn M ht hx h.left h.ordered h.right) (by positivity),
    mul_le_mul_of_nonneg_left
      (nested B l r hn M ht h.sonic h.lo ho h.hi) (by positivity)⟩

theorem candidate_bracket (hn : 1 ≤ n) (M : ℝ) (ht : 0 ≤ t)
    (h : Envelopes L H a b c d) (hz : z ∈ Icc b c)
    (hm : m ∈ Icc L H)
    (he : discrepancy B l r n M t L m = discrepancy B l r n M t m H) :
    floorCost B l r n M t b c z ≤ discrepancy B l r n M t L m ∧
    discrepancy B l r n M t L m ≤ ceilCost B l r n M t L H z ∧
    ceilCost B l r n M t L H z ≤ ceilCost B l r n M t a d z := by
  have ha := h.sonic.trans h.lo
  have f := h.left.trans hz.1
  have g := hz.2.trans h.right
  have w := balance_interval B l r hn M ht ha hm ⟨f,g⟩ he
  refine ⟨max_le ((radius_bracket B l r hn M ht h).1.trans
    (fit_price B l r hn M ht ha hm he).1) ?_,w.2,?_⟩
  · exact (min_le_min (nested B l r hn M ht ha h.left hz.1 le_rfl)
      (nested B l r hn M ht (ha.trans f) le_rfl hz.2 h.right)).trans w.1
  exact max_le_max (nested B l r hn M ht h.sonic h.lo f le_rfl)
    (nested B l r hn M ht (ha.trans f) le_rfl g h.hi)

theorem pressure_report (hn : 1 ≤ n) (M Y Z u v : ℝ) (ht : 0 ≤ t)
    {α β e f : ℝ} (ha : 0 ≤ α) (hab : α ≤ β) (hd : e ≤ f) (he : 1/2 < f)
    (h : Envelopes (recover β e) (recover α f) a b c d)
    (hz : z ∈ Icc b c) (hx : 1 < z) :
    let S := candidates α β e f
    let g := actual M Y Z u v t
    let μ := volume.restrict (B.box l r)
    z ∈ S ∧
    (∀ x ∈ S, moment μ n (g x) (center M t a d) ≤
      ENNReal.ofReal (radiusPower B l r n M t a d)) ∧
    (∀ w, Measurable w → ∀ R, (∀ x ∈ S, moment μ n (g x) w ≤ R) →
      ENNReal.ofReal (radiusPower B l r n M t b c) ≤ R) ∧
    (∀ x ∈ S, moment μ n (g x) (g z) ≤ ENNReal.ofReal (ceilCost B l r n M t a d z)) ∧
    (∀ y ∈ S, ∀ R, (∀ x ∈ S, moment μ n (g x) (g y) ≤ R) →
      ENNReal.ofReal (floorCost B l r n M t b c z) ≤ R) := by
  intro S g μ
  have hs : S ⊆ Ioi 1 := fun _ hy => hy.1
  have hc := closed_range ha hab hd he
  have hc' := corners (x := z) ha hab hd he
  have hl := h.sonic.trans h.lo
  have hz' := hc'.mpr ⟨hx,h.left.trans hz.1,hz.2.trans h.right⟩
  obtain ⟨m,hm,eq⟩ := response_balance B l r hn M t ha hab hd he
  have b₀ := candidate_bracket B l r hn M ht h hz ((corners ha hab hd he).mp hm).2 eq
  refine ⟨hz',?_,?_,?_,?_⟩
  · intro x hx'
    have j := ((corners ha hab hd he).mp hx').2
    exact radius_attained M Y Z u v ht h.sonic hx'.1 ⟨h.lo.trans j.1,j.2.trans h.hi⟩ B l r hn
  · intro w hw R hw'
    exact (ENNReal.ofReal_le_ofReal (radius_bracket B l r hn M ht h).1).trans
      ((response_minimax M Y Z u v ht ha hab hd he B l r hn R).mp ⟨w,hw,hw'⟩)
  · exact (fit_endpoints B l r hn M Y Z u v ht hs hc hl hz' _).mpr
      (ENNReal.ofReal_le_ofReal b₀.2.2)
  intro y hy R hw
  exact (ENNReal.ofReal_le_ofReal b₀.1).trans
    ((fit_minimax B l r hn M Y Z u v ht hs hc hl hm eq R).mp ⟨y,hy,hw⟩)

end Kasumi.Drive.Pressure

namespace Kasumi.Drive.Pressure
open Set

/-- Exact substitution and finite bisection both give valid brackets. -/
def Accepts (k d : ℚ) (p : ℚ × ℚ) :=
  1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ trial k p.1 ≤ max (1/2) d ∧ max (1/2) d ≤ trial k p.2

theorem accepts_iff {k d : ℚ} (hk : 0 ≤ k) (p : ℚ × ℚ) :
    Accepts k d p ↔ Brackets (recover k d) p := by
  have hk' : 0 ≤ (k:ℝ) := by exact_mod_cast hk
  obtain ⟨hx,he⟩ := recover_clipped hk' d
  have h₀ : ((max (1/2) d:ℚ):ℝ) = response k (recover k d) := by
    rw [he]
    rcases le_total (1/2) d with h|h
    · have h' : (1:ℝ)/2 ≤ d := by simpa using (Rat.cast_le (K := ℝ)).mpr h
      rw [max_eq_right h,max_eq_right h']
    have h' : (d:ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr h
    rw [max_eq_left h,max_eq_left h']
    simp
  constructor
  · rintro ⟨hs,ho,h₁,h₂⟩
    have ha : (1:ℝ) ≤ p.1 := by exact_mod_cast hs
    have hb : (1:ℝ) ≤ p.2 := by exact_mod_cast hs.trans ho
    have e := (Rat.cast_le (K := ℝ)).mpr h₁
    have f := (Rat.cast_le (K := ℝ)).mpr h₂
    rw [trial_cast,h₀] at e f
    exact ⟨ha,((strict hk').le_iff_le ha hx).mp e,((strict hk').le_iff_le hx hb).mp f⟩
  intro h
  refine ⟨by exact_mod_cast h.sonic,by exact_mod_cast h.low.trans h.high,?_,?_⟩
  · rw [← Rat.cast_le (K := ℝ),trial_cast,h₀]
    exact (strict hk').monotoneOn h.sonic hx h.low
  rw [← Rat.cast_le (K := ℝ),trial_cast,h₀]
  exact (strict hk').monotoneOn hx (hx.trans h.high) h.high

theorem combine {a b l u : ℚ} (ha : 0 ≤ a) (hab : a ≤ b)
    {p q : ℚ × ℚ} (hp : Accepts b l p) (hq : Accepts a u q) (ho : p.2 ≤ q.1) :
    Envelopes (recover b l) (recover a u) p.1 p.2 q.1 q.2 := by
  have v := (accepts_iff (ha.trans hab) p).mp hp
  have w := (accepts_iff ha q).mp hq
  exact ⟨v.sonic,v.low,v.high,by exact_mod_cast ho,w.low,w.high⟩

theorem finite_envelopes {a b l u : ℚ} (s : Spread a b l u) {n : ℕ}
    (hn : jointSteps a b l u 1 ≤ n) :
    let p := bisect b l n
    let q := bisect a u n
    Accepts b l p ∧ Accepts a u q ∧ p.2 < q.1 ∧
    Envelopes (recover b l) (recover a u) p.1 p.2 q.1 q.2 := by
  intro p q
  have hu := s.nonnegative.trans s.ordered
  have hp := (accepts_iff hu p).mpr (bisect_spec hu l n)
  have hq := (accepts_iff s.nonnegative q).mpr (bisect_spec s.nonnegative u n)
  have w := enough_steps (by norm_num : (0:ℚ) < 1) hn
  have hx : rateCost a b l u / 2^n < 1 := by
    rw [min_self] at w
    exact (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)).trans_lt w
  have ho := separated s hx
  exact ⟨hp,hq,ho,combine s.nonnegative s.ordered hp hq ho.le⟩

end Kasumi.Drive.Pressure

namespace Kasumi.Drive
open General Coupled Set Metric MeasureTheory Validation.Moving

variable (M Y Z : ℝ) {a b u v d e x L H : ℝ} {p : Active.Mixed}
  {W : Set X}

def Possible (b a u v d e x : ℝ) (p : Active.Mixed) :=
  Family M Y Z b a x p ∧ ∃ k ∈ Icc u v, signal k p ∈ Icc d e

theorem reading_set (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M) :
    x ∈ candidates u v d e ↔ ∃ p, Possible M Y Z b a u v d e x p :=
  possible_mach M Y Z hb ha hM d e u v

theorem budget_identity (h : Family M Y Z b a x p) {φ : Scalar} (ht : Test univ φ)
    (hn : ∀ y, 0 ≤ φ y) (r : Readouts) :
    WeakSystem p φ ∧
    (∀ i, physical i → 0 ≤ p.eight φ r i) ∧
    (∑ i, p.eight φ r i) = r.stopped + p.outflow φ - p.reversible φ := by
  obtain ⟨g,k⟩ := h.2.tests φ ht
  exact ⟨k,physical_sign g.localLaws hn r,eight_balance g.localLaws g.test g.finite r⟩

theorem active_budget (hb : 0 < b) (ha : 0 ≤ a) (hx : 1 < x) :
    let p := field M Y Z b a x
    ∃ φ, Test univ φ ∧ (∀ y, 0 ≤ φ y) ∧ φ (Shock.event (wave x) M 1) = 1 ∧
    WeakSystem p φ ∧ ∀ r, (∀ i, physical i → 0 < p.eight φ r i) ∧
    (∑ i, p.eight φ r i) = r.stopped + p.outflow φ - p.reversible φ := by
  have g := canonical M Y Z hb.le ha hx
  obtain ⟨φ,ht,hn,_,h0,h⟩ := Onset.window (wave x) M Y Z hb ha
  exact ⟨φ,ht,hn,h0,(g.2.tests φ ht).2,fun r =>
    ⟨h _ _ r,(budget_identity M Y Z g ht hn r).2.2⟩⟩

theorem fitted_pair (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M) (z ρ : ℝ) :
    Fits (candidates u v d e) L H z ρ ↔
      Possible M Y Z b a u v d e z (field M Y Z b a z) ∧
      ∀ y p, Possible M Y Z b a u v d e y p →
        |y-z| ≤ ρ*(H-L) ∧
        |p.shock (Shock.axis 1) - (field M Y Z b a z).shock (Shock.axis 1)| ≤
          ρ*(heat H-heat L) := by
  constructor
  · rintro ⟨hz,hy,hq⟩
    have g := canonical M Y Z hb ha hz.1
    obtain ⟨k,hk,f⟩ := hz.2
    refine ⟨⟨g,k,hk,by rwa [measured M Y Z hb ha hM g]⟩,?_⟩
    intro y p hp
    have h := (reading_set M Y Z hb ha hM).mpr ⟨_,hp⟩
    rw [(channels M Y Z hb ha hM hp.1).2.2,(channels M Y Z hb ha hM g).2.2]
    exact ⟨hy y h,hq _ (mem_image_of_mem heat h)⟩
  rintro ⟨hz,h⟩
  refine ⟨(reading_set M Y Z hb ha hM).mpr ⟨_,hz⟩,?_,?_⟩
  · intro y hy
    obtain ⟨p,hp⟩ := (reading_set M Y Z hb ha hM).mp hy
    exact (h y p hp).1
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨p,hp⟩ := (reading_set M Y Z hb ha hM).mp hy
  have hf := (h y p hp).2
  rwa [(channels M Y Z hb ha hM hp.1).2.2,(channels M Y Z hb ha hM hz.1).2.2] at hf

theorem uncertain_region (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hW : IsCompact W) (ht : ∀ y ∈ W, 0 ≤ y 0) (hL : 1 < L) (hLH : L ≤ H)
    (h : candidates u v d e ⊆ Icc L H) :
    let z := (L+H)/2
    let r := (H-L)/2
    ∃ K J, Controls M Y Z b a z r W K J ∧
      ∀ x p, Possible M Y Z b a u v d e x p →
        |x-z| ≤ r ∧ FieldReport M z r K J W p (field M Y Z b a z) := by
  intro z r
  have hz : 1 < z-r := by unfold z r; linarith
  obtain ⟨K,J,hh⟩ := controls M Y Z hW ht hb ha hz (by unfold r;linarith)
  refine ⟨_,_,hh,?_⟩
  intro x p hp
  obtain ⟨h₀,h₁⟩ := h ((reading_set M Y Z hb ha hM).mpr ⟨_,hp⟩)
  have e₁ : |x-z| ≤ r := by unfold z r; rw [abs_le]; constructor <;> linarith
  exact ⟨e₁,family_report hb ha hW ht hz hh hp.1 (mem_closedBall.mpr (by rwa [Real.dist_eq]))⟩

end Kasumi.Drive

end

#print axioms Kasumi.Drive.Pressure.nested
#print axioms Kasumi.Drive.Pressure.radius_bracket
#print axioms Kasumi.Drive.Pressure.candidate_bracket
#print axioms Kasumi.Drive.Pressure.pressure_report
#print axioms Kasumi.Drive.Pressure.accepts_iff
#print axioms Kasumi.Drive.Pressure.combine
#print axioms Kasumi.Drive.Pressure.finite_envelopes
#print axioms Kasumi.Drive.reading_set
#print axioms Kasumi.Drive.budget_identity
#print axioms Kasumi.Drive.active_budget
#print axioms Kasumi.Drive.fitted_pair
#print axioms Kasumi.Drive.uncertain_region
