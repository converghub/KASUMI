import ImpactGaugePressure

/-! Ordered algebraic tests. All keys use only ordered-field operations once
the rational inputs are supplied. Retaining weak inequalities in *both*
directions prevents the second squaring from introducing a false equality. -/
noncomputable section
namespace Kasumi.Impact.Gauge
open Set Echo

def SameSign (x y : ℝ) := (x ≤ 0 ↔ y ≤ 0) ∧ (0 ≤ x ↔ 0 ≤ y)

variable {x y z u v w : ℝ}

theorem sign_trans (h : SameSign x y) (k : SameSign y z) : SameSign x z :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩

theorem sign_neg (h : SameSign x y) : SameSign (-x) (-y) := by
  simp only [SameSign,neg_nonpos,neg_nonneg]
  exact ⟨h.2,h.1⟩

theorem sign_zero (h : SameSign x y) : x = 0 ↔ y = 0 := by
  rw [le_antisymm_iff,le_antisymm_iff,h.1,h.2]

theorem sign_strict (h : SameSign x y) : (x < 0 ↔ y < 0) ∧ (0 < x ↔ 0 < y) :=
  ⟨by rw [←not_le,←not_le,h.2],by rw [←not_le,←not_le,h.1]⟩

theorem sign_squares (hu : 0 ≤ u) (hv : 0 ≤ v) :
    SameSign (u-v) (u^2-v^2) := by
  simp only [SameSign,sub_nonpos,sub_nonneg,sq_le_sq₀ hu hv,sq_le_sq₀ hv hu,and_self]

def gap (A B C : ℝ) := A - B - C
def discriminant (A B C : ℝ) := gap A B C ^ 2 - 4*B*C
def compressionKey (A B C : ℝ) :=
  if gap A B C < 0 then -1 else discriminant A B C

theorem sign_compression (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    SameSign (u-w-v) (compressionKey (u^2) (v^2) (w^2)) := by
  rw [show u-w-v = u-(v+w) by ring,compressionKey]
  refine sign_trans (sign_squares hu (add_nonneg hv hw)) ?_
  rw [show u^2 - (v+w)^2 = gap (u^2) (v^2) (w^2) - 2*v*w by unfold gap; ring]
  have hp := mul_nonneg (mul_nonneg zero_le_two hv) hw
  split
  next h =>
    have hn := sub_neg.mpr (h.trans_le hp)
    exact ⟨iff_of_true hn.le (by norm_num),iff_of_false (not_le.mpr hn) (by norm_num)⟩
  next h =>
    rw [discriminant,show 4*v^2*w^2 = (2*v*w)^2 by ring]
    exact sign_squares (le_of_not_gt h) hp

/-- Exact endpoints are ordered by value, irrespective of representation. -/
structure Cut where
  a : ℝ
  b : ℝ
  radicand : 0 ≤ b

def value (s : Cut) := s.a + Real.sqrt s.b
def rational (a : ℝ) : Cut := ⟨a,0,le_rfl⟩

theorem rational_value (a : ℝ) : value (rational a) = a := by simp [value,rational]

theorem enclose_value (s : Cut) (h : Real.sqrt s.b ∈ Icc x y) :
    value s ∈ Icc (s.a+x) (s.a+y) :=
  ⟨add_le_add_left h.1 _,add_le_add_left h.2 _⟩

def cutLeft (s t : Cut) := (s.a-t.a)^2 + s.b - t.b
def cutRight (s t : Cut) := 4*(s.a-t.a)^2*s.b
def leadingKey (s t : Cut) :=
  if cutLeft s t < 0 then cutRight s t - cutLeft s t ^ 2 else cutLeft s t + cutRight s t
def compareKey (s t : Cut) :=
  if s.a < t.a then -leadingKey t s else leadingKey s t

theorem leading_sign {s t : Cut} (h : t.a ≤ s.a) :
    SameSign (value s - value t) (leadingKey s t) := by
  let d := s.a - t.a
  let k := 2*d*Real.sqrt s.b
  have hd : 0 ≤ d := sub_nonneg.mpr h
  have hs := Real.sqrt_nonneg s.b
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg zero_le_two hd) hs
  have hr : cutRight s t = k^2 := by
    unfold cutRight k d
    rw [mul_pow,Real.sq_sqrt s.radicand]
    ring
  rw [show value s - value t = d + Real.sqrt s.b - Real.sqrt t.b by unfold value d; ring]
  refine sign_trans (sign_squares (add_nonneg hd hs) (Real.sqrt_nonneg _)) ?_
  rw [show (d + Real.sqrt s.b)^2 - Real.sqrt t.b ^ 2 = k + cutLeft s t by
    rw [add_sq,Real.sq_sqrt s.radicand,Real.sq_sqrt t.radicand]
    unfold cutLeft k d
    ring,leadingKey,hr]
  split
  next hn =>
    rw [←sub_neg_eq_add,←neg_sq (cutLeft s t)]
    exact sign_squares hk (neg_nonneg.mpr hn.le)
  next hn =>
    have hl := le_of_not_gt hn
    constructor
    · constructor
      · intro he
        have : k = 0 := by linarith only [hk,hl,he]
        rw [this]
        linarith only [he,this]
      · intro he
        have : k = 0 := by nlinarith only [he,hl]
        linarith only [he,this,hl,sq_nonneg k]
    exact iff_of_true (add_nonneg hk hl) (add_nonneg hl (sq_nonneg k))

theorem cut_compare (s t : Cut) : SameSign (value s - value t) (compareKey s t) := by
  rw [compareKey]
  split
  next h =>
    have e := sign_neg (leading_sign h.le)
    rwa [neg_sub] at e
  next h => exact leading_sign (le_of_not_gt h)

theorem cut_le (s t : Cut) : value s ≤ value t ↔ compareKey s t ≤ 0 := by
  rw [←(cut_compare s t).1,sub_nonpos]

theorem cut_eq (s t : Cut) : value s = value t ↔ compareKey s t = 0 := by
  rw [←sign_zero (cut_compare s t),sub_eq_zero]

theorem cut_lt (s t : Cut) : value s < value t ↔ compareKey s t < 0 := by
  rw [←(sign_strict (cut_compare s t)).1,sub_neg]

theorem leading_nonnegative {s t : Cut} (h : 0 ≤ cutLeft s t) :
    0 ≤ leadingKey s t ∧
    (0 < leadingKey s t ↔ 0 < cutLeft s t ∨ 0 < cutRight s t) := by
  have hr : 0 ≤ cutRight s t := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) s.radicand
  rw [leadingKey,if_neg (not_lt.mpr h)]
  refine ⟨add_nonneg h hr,?_⟩
  constructor
  · intro e
    rcases lt_or_ge 0 (cutLeft s t) with a|a
    · exact Or.inl a
    · exact Or.inr (by linarith)
  · rintro (e|e) <;> linarith

end Kasumi.Impact.Gauge
#print axioms Kasumi.Impact.Gauge.sign_trans
#print axioms Kasumi.Impact.Gauge.sign_neg
#print axioms Kasumi.Impact.Gauge.sign_zero
#print axioms Kasumi.Impact.Gauge.sign_strict
#print axioms Kasumi.Impact.Gauge.sign_squares
#print axioms Kasumi.Impact.Gauge.sign_compression
#print axioms Kasumi.Impact.Gauge.rational_value
#print axioms Kasumi.Impact.Gauge.enclose_value
#print axioms Kasumi.Impact.Gauge.leading_sign
#print axioms Kasumi.Impact.Gauge.cut_compare
#print axioms Kasumi.Impact.Gauge.cut_le
#print axioms Kasumi.Impact.Gauge.cut_eq
#print axioms Kasumi.Impact.Gauge.cut_lt
#print axioms Kasumi.Impact.Gauge.leading_nonnegative
