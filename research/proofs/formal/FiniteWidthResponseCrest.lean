import FiniteWidthResponseRoots

/-! The endpoint sum cannot dip below both of its boundary values as a short window sweeps across a strict interior crest. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

variable {f : ℕ → ℝ} {w a : ℝ}

theorem rising_somewhere (h : x<y) (he : p.eval x<p.eval y) :
    ∃ z∈Ioo x y, 0<(derivative p).eval z := by
  obtain ⟨z,hz,hu⟩ := mean p h
  have hs := sub_pos.mpr he
  rw [hu] at hs
  exact ⟨_,hz,(mul_pos_iff_of_pos_left (sub_pos.mpr h)).mp hs⟩

theorem falling_somewhere (h : x<y) (he : p.eval y<p.eval x) :
    ∃ z∈Ioo x y, (derivative p).eval z<0 := by
  obtain ⟨z,hz,hu⟩ := mean p h
  have hs := sub_neg.mpr he
  rw [hu] at hs
  exact ⟨_,hz,lt_of_not_ge (fun hg => (not_le_of_gt hs) (mul_nonneg (sub_pos.mpr h).le hg))⟩

theorem valley (h : x<z) (h' : z<y) (hu : p.eval z < p.eval x) (hv : p.eval z < p.eval y)
    (ht : 0<(derivative p).eval x) :
    ∃ u v, x<u ∧ u<v ∧ v<y ∧ (derivative p).eval u=0 ∧ (derivative p).eval v=0 := by
  obtain ⟨s,hs,hs'⟩ := falling_somewhere h hu
  obtain ⟨t,ht',ht''⟩ := rising_somewhere h' hv
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Ioo' hs.1.le (derivative p).continuousOn
    (show (0:ℝ)∈Ioo ((derivative p).eval s) ((derivative p).eval x) from ⟨hs',ht⟩)
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Ioo (hs.2.trans ht'.1).le (derivative p).continuousOn
    (show (0:ℝ)∈Ioo ((derivative p).eval s) ((derivative p).eval t) from ⟨hs',ht''⟩)
  exact ⟨u,v,hu.1,hu.2.trans hv.1,hv.2.trans ht'.2,hu',hv'⟩

theorem gap_rising (hf : Split (derivative p) n f) (hc : (derivative p).coeff n≠0)
    (hm : Mesh n f) (hi : i<n) (hw : w<1) (h : f i-w<a) (ha : a<f i)
    (he : p.eval a<p.eval (f i)) : 0<(derivative (pair p w)).eval (f i-w) := by
  rw [pair_d,pair_eval,sub_add_cancel,hf.2.2 _ hi,add_zero]
  obtain ⟨z,hz,hz'⟩ := rising_somewhere ha he
  by_contra! hh
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc (h.trans hz.1).le (derivative p).continuousOn
    (show (0:ℝ)∈Icc ((derivative p).eval (f i-w)) ((derivative p).eval z) from ⟨hh,hz'.le⟩)
  exact left_nonzero hf hc hm hi ((sub_lt_sub_left hw _).trans_le hx.1) (hx.2.trans_lt hz.2) hx'

theorem crest_control (hf : Split (derivative p) n f) (hc : (derivative p).coeff n≠0)
    (hm : Mesh n f) (hi : i<n) (hw : 0<w) (hw' : w<1)
    (h : f i-w<a) (ha : a<f i) (he : p.eval a<p.eval (f i))
    (h₁ : p.eval (f i)-p.eval (f i-w)≤1) (h₂ : p.eval (f i)-p.eval (f i+w)≤1) :
    2*p.eval (f i)-p.eval a-p.eval (a+w)≤1 := by
  by_contra! hh
  obtain ⟨x,y,hx,hxy,hy,hx',hy'⟩ := valley h ha (p:=pair p w)
    (by rw [pair_eval,pair_eval,sub_add_cancel];linarith only [h₁,hh])
    (by rw [pair_eval,pair_eval];linarith only [h₂,hh]) (gap_rising hf hc hm hi hw' h ha he)
  rw [pair_d] at hx' hy'
  exact no_double hf hc hm hi hw hw' hx hxy hy hx' hy'

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.rising_somewhere
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.falling_somewhere
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.valley
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.gap_rising
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.crest_control
