import BalancedFit

/-! Increasing either endpoint outwards adds a nonnegative amount of Peano mass, with its response controlled on the larger interval. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

variable {c : Range}

theorem amplitude_mono (h : span c≤span b) (N : ℕ) : amplitude c N≤amplitude b N := by
  have hc : 0≤span c/2 := by unfold span;linarith only [c.valid]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hc (by linarith only [h]) N) (by positivity)

theorem other_widths (h : Smooth a (N+1) D) (hn : 2≤N) (hb : b.lo<b.hi)
    (hl : a.lo≤b.lo) (hh : b.hi≤a.hi) (hl' : b.lo≤c.lo) (hh' : c.hi=b.hi) :
    ∃ z, Admits a z ∧ extremum b N D-extremum c N D=
      (amplitude b N-amplitude c N)*D N z := by
  let s := (b.hi-c.lo)/(b.hi-b.lo)
  have ht : 0<b.hi-b.lo := sub_pos.mpr hb
  have hs : 0≤s := div_nonneg (sub_nonneg.mpr (c.valid.trans_eq hh')) ht.le
  have hs' : s≤1 := (div_le_one ht).mpr (sub_le_sub_left hl' _)
  apply homothety h hn hb hl hh (hl.trans hl') (hh'.trans_le hh)
    (.inr rfl) hs hs'
  · rw [affine,show s=(b.hi-c.lo)/(b.hi-b.lo) from rfl,
      show b.lo-b.hi= -(b.hi-b.lo) by ring,mul_neg,div_mul_cancel₀ _ ht.ne'];ring
  simp [affine,hh']

theorem nest (h : Smooth b (N+1) D) (hn : 2≤N) (hc : c.lo<c.hi)
    (hl : b.lo≤c.lo) (hh : c.hi≤b.hi) {w : ℝ} (hw : ∀ z, Admits b z → w≤D N z) :
    (amplitude b N-amplitude c N)*w ≤ extremum b N D-extremum c N D := by
  let v : Range := ⟨b.lo,c.hi,b.strong,hl.trans hc.le⟩
  have hv : v.lo<v.hi := hl.trans_lt hc
  have hb := (hl.trans_lt hc).trans_le hh
  obtain ⟨x,hx,he⟩ := two_widths (b:=b) (c:=v) h hn hb rfl le_rfl rfl hh
  obtain ⟨y,hy,hf⟩ := other_widths (b:=v) (c:=c) h hn hv le_rfl hh hl rfl
  have ha : span c≤span v := by simp only [span,v];linarith only [hl]
  have hd : span v≤span b := by simp only [span,v];linarith only [hh]
  linarith only [he,hf,mul_le_mul_of_nonneg_left (hw x hx)
    (sub_nonneg.mpr (amplitude_mono hd N)),mul_le_mul_of_nonneg_left (hw y hy)
    (sub_nonneg.mpr (amplitude_mono ha N))]

theorem nested_rate (hn : 2≤N) (hc : c.lo<c.hi) (hl : b.lo≤c.lo) (hh : c.hi≤b.hi) :
    (amplitude b N-amplitude c N)*pole N b.hi ≤ splitRate b N-splitRate c N := by
  rw [←pole_value hn,←pole_value hn]
  exact nest (pole_smooth b _) hn hc hl hh (fun z hz => (pole_limits N z hz).1)

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.amplitude_mono
#print axioms Kasumi.Buried.Moment.Balanced.other_widths
#print axioms Kasumi.Buried.Moment.Balanced.nest
#print axioms Kasumi.Buried.Moment.Balanced.nested_rate
