import FiniteWidthActive

/-! The first positive zero of a computable polynomial locates the sharp end of the first regime. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

theorem critical_one : Critical 1 1 := by
  have hc : clear 1 1 := (gate_last le_rfl).ge
  have hh := bracket le_rfl one_pos hc
  norm_num at hh
  exact ⟨one_pos,hc,le_antisymm hh.2 hh.1⟩

theorem critical_exists (hn : 1≤n) : ∃ r, Critical n r := by
  rcases hn.eq_or_lt with he|he
  · subst n;exact ⟨1,critical_one⟩
  let a := (1:ℝ)/n^2
  let b := (4:ℝ)/3/n^2
  have ha : 0<a := by unfold a;positivity
  have hab : a≤b := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hn₂ : (n:ℝ)^2≠0 := by positivity
  have hu : (n:ℝ)^2*a=1 := mul_div_cancel₀ _ hn₂
  have hv : (n:ℝ)^2*b=4/3 := mul_div_cancel₀ _ hn₂
  have hl := (safe_active hn ha hu.le).2.2
  have hc := cap_clear he (r:=b) hv.le
  have hr : (threshold n).eval b≤0 := by
    by_contra! hh
    exact (clear_cap hn (ha.trans_le hab) hc hh.le).ne hv
  obtain ⟨r,hh,h₀⟩ := intermediate_value_Icc' hab (threshold n).continuousOn
    (show (0:ℝ)∈Icc ((threshold n).eval b) ((threshold n).eval a) from ⟨hr,hl⟩)
  exact ⟨r,ha.trans_le hh.1,le_trans hh.2 hc,h₀⟩

theorem critical_unique (hn : 1≤n) : ∃! r, Critical n r := by
  obtain ⟨r,hr⟩ := critical_exists hn
  exact ⟨r,hr,fun s hs => le_antisymm ((active_range hr hn hs.1).mp (critical_active hs hn))
    ((active_range hs hn hr.1).mp (critical_active hr hn))⟩

theorem critical_brackets (hn : 2≤n) (h : Critical n r) : 1<(n:ℝ)^2*r ∧ (n:ℝ)^2*r<4/3 := by
  have hl := better hn h.1 h.2.1
  rw [h.2.2] at hl
  exact ⟨by linarith only [hl],clear_cap (by omega) h.1 h.2.1 h.2.2.ge⟩

theorem critical_least (hn : 1≤n) (h : Critical n r) :
    IsLeast {x : ℝ | 0<x ∧ (threshold n).eval x=0} r := by
  refine ⟨⟨h.1,h.2.2⟩,?_⟩
  intro x hx
  by_contra! hh
  exact (falling hn hx.1 hh h.2.1).ne (h.2.2.trans hx.2.symm)

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.critical_one
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.critical_exists
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.critical_unique
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.critical_brackets
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.critical_least
