import WindowFactor

/-! Dyadic calibration of the rational nested family. For k>1 no two widths
deliver the same k. One closed bracket works for approximation and exact
rational reconstruction. -/
namespace Kasumi.Window
open RawRank Condition Condition.RealCenter
variable {w x y k l u : ℚ} {I : Span}

theorem cubic_strict (hx : 1≤x) (h : x<y) :
    3*y-y^3<3*x-x^3 := by
  have hp : (0:ℚ)<y := by linarith only [hx,h]
  have h₀ : 3<x^2+x*y+y^2 := by
    have hxy := mul_le_mul_of_nonneg_right hx hp.le
    nlinarith only [hx,h,hxy]
  linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr h₀)]

theorem width_unique (hx : 1≤x) (hy : 1≤y) (hk : 1<k)
    (h₁ : factor x=k) (h₂ : factor y=k) : x=y := by
  have h := ((factor_gap hx hk).mp h₁).trans ((factor_gap hy hk).mp h₂).symm
  exact le_antisymm (le_of_not_gt fun he => (cubic_strict hy he).ne h)
    (le_of_not_gt fun he => (cubic_strict hx he).ne h.symm)

def splitWidth (k : ℚ) (I : Span) : Span :=
  let m := (I.1+I.2)/2
  if k<factor m then (m,I.2) else (I.1,m)

def widths (k : ℚ) : ℕ → Span
  | 0 => (1,2)
  | n+1 => splitWidth k (widths k n)

structure Brackets (k : ℚ) (I : Span) : Prop where
  first : 1≤I.1
  order : I.1≤I.2
  last : I.2≤2
  below : factor I.2≤k
  above : k≤factor I.1

theorem split_width (h : Brackets k I) :
    Brackets k (splitWidth k I) ∧ (splitWidth k I).2-(splitWidth k I).1=(I.2-I.1)/2 := by
  have hl : I.1≤(I.1+I.2)/2 := by linarith only [h.order]
  have hu : (I.1+I.2)/2≤I.2 := by linarith only [h.order]
  unfold splitWidth
  dsimp only
  split
  · rename_i he
    exact ⟨⟨h.first.trans hl,hu,h.last,h.below,he.le⟩,by dsimp; ring⟩
  rename_i he
  exact ⟨⟨h.first,hl,hu.trans h.last,not_lt.mp he,h.above⟩,by dsimp; ring⟩

theorem bisect_widths (hk : k∈Set.Icc (1:ℚ) 2) (n : ℕ) :
    Brackets k (widths k n) ∧ (widths k n).2-(widths k n).1=1/2^n := by
  induction n with
  | zero =>
    change Brackets k (1,2) ∧ (2:ℚ)-1=1/2^0
    refine ⟨⟨le_rfl,by norm_num,le_rfl,?_,?_⟩,by norm_num⟩
    · convert hk.1 using 1
      norm_num [factor,premiumAt,notch]
    convert hk.2 using 1
    norm_num [factor,premiumAt,notch]
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := split_width ih.1
    exact ⟨h₁, by rw [widths,h₂,ih.2,pow_succ]; ring⟩

theorem contains_width (hi : Brackets k I) (hk : 1<k) (hw : w∈Set.Icc (1:ℚ) 2)
    (hf : factor w=k) : w∈Set.Icc I.1 I.2 := by
  constructor
  · by_contra! h
    have ha := (factor_difference hw.1 (hi.order.trans hi.last) h.le).1
    have he := le_antisymm (ha.trans hf.le) hi.above
    exact h.ne (width_unique hw.1 hi.first hk hf he)
  by_contra! h
  have ha := (factor_difference (hi.first.trans hi.order) hw.2 h.le).1
  have he := le_antisymm hi.below (hf.ge.trans ha)
  exact h.ne (width_unique (hi.first.trans hi.order) hw.1 hk he hf)

theorem approximate_widths (hk : k∈Set.Icc (1:ℚ) 2) (n : ℕ) :
    let I := widths k (n+3)
    1≤I.1 ∧ I.1≤I.2 ∧ I.2≤2 ∧ factor I.2≤k ∧ k≤factor I.1 ∧
      factor I.1-factor I.2≤1/2^n := by
  obtain ⟨h,he⟩ := bisect_widths hk (n+3)
  refine ⟨h.first,h.order,h.last,h.below,h.above,?_⟩
  refine (factor_difference h.first h.last h.order).2.trans ?_
  rw [he,pow_add]
  have hp : (0:ℚ)<2^n := pow_pos (by norm_num) _
  rw [← mul_div_assoc,div_le_div_iff₀ (mul_pos hp (by norm_num)) hp]
  linarith only [hp]

end Kasumi.Window
#print axioms Kasumi.Window.cubic_strict
#print axioms Kasumi.Window.width_unique
#print axioms Kasumi.Window.split_width
#print axioms Kasumi.Window.bisect_widths
#print axioms Kasumi.Window.contains_width
#print axioms Kasumi.Window.approximate_widths
