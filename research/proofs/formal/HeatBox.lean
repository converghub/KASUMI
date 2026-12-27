import EndTrace

/-! Only the exponential of the full width and two tangential slip
measurements are needed. A shock location and a resolved front are not
inputs. Missing signal causes an explicit conservative fallback. -/
noncomputable section
namespace Kasumi.HeatBox
open StableHeat EndTrace Real

structure Band where
  lo : ℝ
  hi : ℝ
def In (b : Band) (x : ℝ) := b.lo ≤ x ∧ x ≤ b.hi
def span (v e : ℝ) : Band := ⟨v-e,v+e⟩
def gap (b c : Band) : Band := ⟨b.lo-c.hi,b.hi-c.lo⟩
def mag (b : Band) := max (-b.lo) b.hi
def width (b : Band) := b.hi - b.lo

theorem of_abs {v x e : ℝ} (h : |x-v| ≤ e) : In (span v e) x := by
  rw [abs_le] at h
  simp only [In,span]
  constructor <;> linarith

theorem sub {b c : Band} {x y : ℝ} (hb : In b x) (hc : In c y) : In (gap b c) (x-y) :=
  ⟨sub_le_sub hb.1 hc.2,sub_le_sub hb.2 hc.1⟩

theorem absolute {b : Band} {x : ℝ} (h : In b x) : |x| ≤ mag b := by
  rw [abs_le,mag]
  exact ⟨(neg_le.mpr (le_max_left _ _)).trans h.1,h.2.trans (le_max_right _ _)⟩

theorem decision {b : Band} {x : ℝ} (h : In b x) :
    (0 < b.lo → 0 < x) ∧ (b.hi < 0 → x < 0) :=
  ⟨fun h' => h'.trans_le h.1,fun h' => h.2.trans_lt h'⟩

theorem clip_mono : Monotone clip :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem ratio_order {E F p q u v : ℝ} (hE : 0 ≤ E) (hEF : E ≤ F)
    (hp : 0 < p) (hu : u ≤ 1) (hpu : p ≤ u)
    (hv : 0 ≤ v) (hvq : v ≤ q) :
    ratio E u v ≤ ratio F p q := by
  have hu' := hp.trans_le hpu
  have hq := hv.trans hvq
  have ha : v / (1+v) ≤ q / (1+q) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hb : (1-u)/u ≤ (1-p)/p := by
    rw [div_le_div_iff₀ hu' hp]
    linarith
  have hc (A x y : ℝ) :
      ratio A x y = A * (y/(1+y))*((1-x)/x) := by
    rw [ratio]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hc,hc]
  exact mul_le_mul (mul_le_mul hEF ha (by positivity) (hE.trans hEF)) hb
    (div_nonneg (sub_nonneg.mpr hu) hu'.le) (by have := hE.trans hEF; positivity)

theorem monotone {E F p q u v : ℝ} (hE : 0 ≤ E) (hEF : E ≤ F)
    (hp : 0 < p) (hu : u ≤ 1) (hpu : p ≤ u)
    (hv : 0 ≤ v) (hvq : v ≤ q) :
    shockRate F p q ≤ shockRate E u v := by
  have ha := ratio_order hE hEF hp hu hpu hv hvq
  have hb := ratio_pos hE (hp.le.trans hpu) hu hv
  have hc := hb.trans ha
  have hd : decode F p q ≤ decode E u v := by
    rw [decode,decode,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact sub_nonneg.mp (StableHeat.increment (safe _).1 (safe _).2 (clip_mono hd)).1

structure Sample where
  duration : ℝ
  E : Band
  left : Band
  right : Band

def shockBand (m : Sample) : Band :=
  if 0 < m.left.lo then
    ⟨m.duration*shockRate m.E.hi m.left.lo m.right.hi,
     m.duration*shockRate m.E.lo m.left.hi m.right.lo⟩
  else ⟨0,m.duration*8⟩

def dragBand (m : Sample) : Band :=
  ⟨m.duration*dragRate m.left.lo m.right.hi,
   m.duration*dragRate m.left.hi m.right.lo⟩

structure Valid (m : Sample) (E p q : ℝ) : Prop where
  time : 0 ≤ m.duration
  exp : In m.E E
  exp_lo : 0 ≤ m.E.lo
  upstream : In m.left p
  downstream : In m.right q
  lo : 0 ≤ m.left.lo
  hi : m.left.hi ≤ 1
  right : 0 ≤ m.right.lo

theorem enclose {m : Sample} {E p q : ℝ} (h : Valid m E p q) :
    In (shockBand m) (m.duration*shockRate E p q) ∧
    In (dragBand m) (m.duration*dragRate p q) := by
  obtain ⟨ht,⟨ha,hb⟩,hf,⟨hc,hd⟩,⟨he,hg⟩,hh,hi,hj⟩ := h
  constructor
  · unfold shockBand
    split
    next hk =>
      exact ⟨mul_le_mul_of_nonneg_left
        (monotone (hf.trans ha) hb hk (hd.trans hi) hc (hj.trans he) hg) ht,
        mul_le_mul_of_nonneg_left (monotone hf ha (hk.trans_le hc) hi hd hj he) ht⟩
    next =>
      have hv := safe (decode E p q)
      have h1 := (StableHeat.increment (by norm_num : (0:ℝ) ≤ 0) hv.2 hv.1).1
      have h2 := (StableHeat.increment hv.1 (by norm_num : (1:ℝ) ≤ 1) hv.2).1
      have h0 : H 0 = 0 := by norm_num [H]
      have h8 : H 1 = 8 := by norm_num [H]
      rw [h0] at h1
      rw [h8] at h2
      exact ⟨mul_nonneg ht (by simpa [shockRate] using h1),
        mul_le_mul_of_nonneg_left (sub_nonneg.mp h2) ht⟩
  have h1 := pow_le_pow_left₀ hh hc 2
  have h2 := pow_le_pow_left₀ (hh.trans hc) hd 2
  have h3 := pow_le_pow_left₀ hj he 2
  have h4 := pow_le_pow_left₀ (hj.trans he) hg 2
  exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_sub h1 h4) (by norm_num)) ht,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_sub h2 h3) (by norm_num)) ht⟩

end Kasumi.HeatBox
#print axioms Kasumi.HeatBox.of_abs
#print axioms Kasumi.HeatBox.sub
#print axioms Kasumi.HeatBox.absolute
#print axioms Kasumi.HeatBox.decision
#print axioms Kasumi.HeatBox.clip_mono
#print axioms Kasumi.HeatBox.ratio_order
#print axioms Kasumi.HeatBox.monotone
#print axioms Kasumi.HeatBox.enclose
