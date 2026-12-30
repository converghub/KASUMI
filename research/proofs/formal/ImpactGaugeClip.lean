import ImpactGaugeCompression
import ImpactGaugeRelease

/-! Cellwise verification of the pressure inverse. The endpoint and adjacent
sample enclosures are hypotheses. The analytic bounds cover every real
exponent in the cell, including zero-width cells and the two limiting gases. -/
noncomputable section
namespace Kasumi.Impact.Gauge
open Set Echo

variable {o : Shot} {L : Load} {x l r g p q s t : ℝ}

theorem chord_upper {f : ℝ → ℝ} (hg : g ∈ Icc l r) (h : 0 ≤ chord l g r f)
    (hl : f l ≤ p) (hr : f r ≤ q) : f g ≤ max p q := by
  rcases (hg.1.trans hg.2).eq_or_lt with he|he
  · rw [le_antisymm hg.2 (he.ge.trans hg.1)]
    exact hr.trans (le_max_right _ _)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  unfold chord at h
  linarith only [h,mul_le_mul_of_nonneg_left (hl.trans (le_max_left p q)) (sub_nonneg.mpr hg.2),
    mul_le_mul_of_nonneg_left (hr.trans (le_max_right p q)) (sub_nonneg.mpr hg.1)]

def secantFloor (inner outer : ℝ) := inner + min 0 (inner - outer)

theorem sample_bound {h y z u v : ℝ} (hh : 0 < h) (ht : t ∈ Icc 0 h)
    (hc : 0 ≤ t*z + h*y - (t+h)*u) (hi : v ≤ u) (ho : z ≤ p) :
    secantFloor v p ≤ y := by
  apply le_of_mul_le_mul_left _ hh
  have hk := mul_le_mul_of_nonneg_left (min_le_right (0:ℝ) (v-p)) ht.1
  have hw := mul_le_mul_of_nonpos_right ht.2 (min_le_left (0:ℝ) (v-p))
  unfold secantFloor
  linarith only [hk,hw,hc,mul_le_mul_of_nonneg_left hi (add_nonneg ht.1 hh.le),
    mul_le_mul_of_nonneg_left ho ht.1]

theorem left_secant {f : ℝ → ℝ} (hg : g ∈ Icc l r)
    (h : 0 ≤ chord (l-(r-l)) l g f) (hl : p ≤ f l) (hp : f (l-(r-l)) ≤ q) :
    secantFloor p q ≤ f g := by
  rcases (hg.1.trans hg.2).eq_or_lt with he|he
  · rw [le_antisymm (hg.2.trans he.ge) hg.1]
    exact (add_le_of_nonpos_right (min_le_left _ _)).trans hl
  refine sample_bound (sub_pos.mpr he) (t := g-l)
    ⟨sub_nonneg.mpr hg.1,sub_le_sub_right hg.2 _⟩ ?_ hl hp
  unfold chord at h
  linarith only [h]

theorem right_secant {f : ℝ → ℝ} (hg : g ∈ Icc l r)
    (h : 0 ≤ chord g r (r+(r-l)) f) (hr : p ≤ f r) (hp : f (r+(r-l)) ≤ q) :
    secantFloor p q ≤ f g := by
  rcases (hg.1.trans hg.2).eq_or_lt with he|he
  · rw [le_antisymm hg.2 (he.ge.trans hg.1)]
    exact (add_le_of_nonpos_right (min_le_left _ _)).trans hr
  refine sample_bound (sub_pos.mpr he) (t := r-g)
    ⟨sub_nonneg.mpr hg.2,sub_le_sub_left hg.1 _⟩ ?_ hr hp
  unfold chord at h
  linarith only [h]

/-- Only actually available neighbors are used. Missing samples never carry
a sign. With neither neighbor we revert to the physical piston bound. -/
def cellFloor (p s base : ℝ) : Option ℝ → Option ℝ → ℝ
  | some u, some v => max (secantFloor p u) (secantFloor s v)
  | some u, none => secantFloor p u
  | none, some v => secantFloor s v
  | none, none => base

def Neighbor (o : Shot) (L : Load) (x z : ℝ) (u : Option ℝ) :=
  ∀ k, u = some k → z ∈ Icc 1 o.G ∧ margin o L x z ≤ k

theorem clip_release (hx : 0 < x) (hd : x ≤ o.d) (hl : 1 ≤ l) (hr : r ≤ o.G)
    (hg : g ∈ Icc l r) (hL : margin o L x l ∈ Icc p q) (hR : margin o L x r ∈ Icc s t)
    {base : ℝ} (hb : base ≤ o.piston - L.v x) {u v : Option ℝ}
    (hu : Neighbor o L x (l-(r-l)) u) (hv : Neighbor o L x (r+(r-l)) v) :
    margin o L x g ∈ Icc (cellFloor p s base u v) (max q t) := by
  have hw := sub_nonneg.mpr (hg.1.trans hg.2)
  have ha (k : ℝ) (h : u = some k) : secantFloor p k ≤ margin o L x g := by
    have hn := hu k h
    exact left_secant hg (release_convex L hx hd hn.1.1
      ⟨sub_le_self _ hw,hg.1⟩ (hg.2.trans hr)) hL.1 hn.2
  have hc (k : ℝ) (h : v = some k) : secantFloor s k ≤ margin o L x g := by
    have hn := hv k h
    exact right_secant hg (release_convex L hx hd (hl.trans hg.1)
      ⟨hg.2,le_add_of_nonneg_right hw⟩ hn.1.2) hR.1 hn.2
  refine ⟨?_,chord_upper hg (release_convex L hx hd hl hg hr) hL.2 hR.2⟩
  cases h₁ : u <;> cases h₂ : v
  · exact hb.trans (release_floor L hx hd ⟨hl.trans hg.1,hg.2.trans hr⟩)
  · exact hc _ h₂
  · exact ha _ h₁
  · exact max_le (ha _ h₁) (hc _ h₂)

theorem clip_compress (hx : o.d ≤ x) (hl : 1 ≤ l) (hg : g ∈ Icc l r)
    (hL : p ≤ margin o L x l) (hR : margin o L x r ≤ q) :
    margin o L x g ∈ Icc p q := by
  have hm := margin_mono L hx
  have h := hl.trans hg.1
  exact ⟨hL.trans (hm hl h hg.1),(hm h (h.trans hg.2) hg.2).trans hR⟩

theorem clip_decision {a : Fluid} (ha : Fits o a) (hx : 0 < x)
    (hb : margin o L x a.g.γ ∈ Icc p q) :
    (q < 0 → (incident o a).star L < x) ∧
    (0 ≤ p → x ≤ (incident o a).star L) ∧
    (0 < p → x < (incident o a).star L) ∧
    (q ≤ 0 → (incident o a).star L ≤ x) := by
  have low := pressure_ge_iff ha L hx
  have high := pressure_le_iff ha L hx
  exact ⟨fun h => lt_of_not_ge (fun k => not_le.mpr (hb.2.trans_lt h) (low.mp k)),
    fun h => low.mpr (h.trans hb.1),
    fun h => lt_of_not_ge (fun k => not_le.mpr (h.trans_le hb.1) (high.mp k)),
    fun h => high.mpr (hb.2.trans h)⟩

end Kasumi.Impact.Gauge
#print axioms Kasumi.Impact.Gauge.chord_upper
#print axioms Kasumi.Impact.Gauge.sample_bound
#print axioms Kasumi.Impact.Gauge.left_secant
#print axioms Kasumi.Impact.Gauge.right_secant
#print axioms Kasumi.Impact.Gauge.clip_release
#print axioms Kasumi.Impact.Gauge.clip_compress
#print axioms Kasumi.Impact.Gauge.clip_decision
