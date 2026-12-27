import FiniteWidthPotential

/-! A compactness argument replaces the uncountably many shorter increments by a spacing test for stationary points and interval endpoints. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

/-- A bound for every ordered pair at distance at most d. -/
def Budget (p : ℝ[X]) (B d A : ℝ) :=
  ∀ x y, 0≤x → x≤y → y≤B → y-x≤d → |p.eval y-p.eval x|≤A

/-- Include the two boundary points in the separation condition. -/
def Apart (p : ℝ[X]) (B : ℝ) :=
  ∀ x y, 0≤x → x<y → y≤B →
    (x=0 ∨ (derivative p).eval x=0) → (y=B ∨ (derivative p).eval y=0) → 1≤y-x

def Whole (p : ℝ[X]) (B : ℝ) :=
  ∀ x, 0≤x → x+1≤B → |p.eval (x+1)-p.eval x|≤1

theorem strict_gap (h : Whole p B) (hx : 0≤x) (hxy : x≤y) (hy : y≤B)
    (hw : y-x≤1) (he : 1<p.eval y-p.eval x) : x<y ∧ y<x+1 := by
  refine ⟨lt_of_le_of_ne hxy ?_,lt_of_le_of_ne (by linarith only [hw]) ?_⟩
  · intro hh;rw [hh] at he;linarith only [he]
  intro hh
  rw [hh] at he hy
  exact (not_le_of_gt he) (abs_le.mp (h _ hx hy)).2

theorem test_up (h : Whole p B) (ha : Apart p B) (hx : 0≤x) (hxy : x≤y) (hy : y≤B)
    (hw : y-x≤1) : p.eval y-p.eval x≤1 := by
  by_contra! hh
  have h₁ : x∈Icc (max 0 (y-1)) y := ⟨max_le hx (by linarith only [hw]),hxy⟩
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn ⟨x,h₁⟩ p.continuousOn
  obtain ⟨hu₁,hu₂⟩ := max_le_iff.mp hu.1
  have he : 1<p.eval y-p.eval u := hh.trans_le (sub_le_sub_left (hm h₁) _)
  obtain ⟨huy,hyu⟩ := strict_gap h hu₁ hu.2 hy (by linarith only [hu₂]) he
  have hs : u=0 ∨ (derivative p).eval u=0 := by
    rcases hu₁.eq_or_lt with h₀|h₀
    · exact Or.inl h₀.symm
    right
    rw [←Polynomial.deriv]
    exact (hm.isLocalMin (Icc_mem_nhds (max_lt h₀ (by linarith only [hyu])) huy)).deriv_eq_zero
  have h₂ : y∈Icc u (min B (u+1)) := ⟨hu.2,le_min hy hyu.le⟩
  obtain ⟨v,hv,hn⟩ := isCompact_Icc.exists_isMaxOn ⟨y,h₂⟩ p.continuousOn
  obtain ⟨hv₁,hv₂⟩ := le_min_iff.mp hv.2
  have hf : 1<p.eval v-p.eval u := he.trans_le (sub_le_sub_right (hn h₂) _)
  obtain ⟨huv,hvu⟩ := strict_gap h hu₁ hv.1 hv₁ (by linarith only [hv₂]) hf
  have ht : v=B ∨ (derivative p).eval v=0 := by
    rcases hv₁.eq_or_lt with h₀|h₀
    · exact Or.inl h₀
    right
    rw [←Polynomial.deriv]
    exact (hn.isLocalMax (Icc_mem_nhds huv (lt_min h₀ hvu))).deriv_eq_zero
  linarith only [ha u v hu₁ huv hv₁ hs ht,hvu]

theorem test_all (h : Whole p B) (ha : Apart p B) : Budget p B 1 1 := by
  have hg : Whole (-p) B := by
    intro x hx hy
    rw [eval_neg,eval_neg,neg_sub_neg,abs_sub_comm]
    exact h x hx hy
  have hu : Apart (-p) B := by simpa [Apart,derivative_neg] using ha
  intro x y hx hxy hy hw
  have hv := test_up hg hu hx hxy hy hw
  rw [eval_neg,eval_neg] at hv
  exact abs_le.mpr ⟨by linarith only [hv],test_up h ha hx hxy hy hw⟩

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.strict_gap
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.test_up
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.test_all
