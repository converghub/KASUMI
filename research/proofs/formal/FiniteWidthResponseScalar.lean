import FiniteWidthResponseWindow

/-! The clipped endpoint response works even for a report outside the unit interval. A midpoint shared by two possible inputs proves the lower bound for every response rule. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {F : ℝ → ℝ}

def leftEnd {K : Type} [_root_.Field K] [LinearOrder K] (d v : K) := max 0 (v-d)
def rightEnd {K : Type} [_root_.Field K] [LinearOrder K] (d v : K) := min 1 (v+d)
def endpoints (p : ℝ[X]) (d v : ℝ) :=
  (p.eval (leftEnd d v)+p.eval (rightEnd d v))/2

def Responsive (d : ℝ) (p : ℝ[X]) (F : ℝ → ℝ) (A : ℝ) :=
  ∀ x∈Icc (0:ℝ) 1, ∀ v∈Icc (0:ℝ) 1, |x-v|≤d → |p.eval x-F v|≤A

theorem clipped (hx : x∈Icc (0:ℝ) 1) (h : |x-v|≤d) :
    x∈Icc (leftEnd d v) (rightEnd d v) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  exact ⟨max_le hx.1 (by linarith only [h₁]),le_min hx.2 (by linarith only [h₂])⟩

theorem unclipped (h : x∈Icc (leftEnd d v) (rightEnd d v)) :
    x∈Icc (0:ℝ) 1 ∧ |x-v|≤d := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h.1
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h.2
  exact ⟨⟨h₁,h₃⟩,abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₄]⟩⟩

theorem clip_width (d v : ℝ) : rightEnd d v-leftEnd d v≤2*d := by
  unfold leftEnd rightEnd
  linarith only [min_le_right (1:ℝ) (v+d),le_max_right (0:ℝ) (v-d)]

theorem endpoint_bound (hn : 1≤n) (h : Eligible n (2*d))
    (hx : x∈Icc (0:ℝ) 1) (he : |x-v|≤d) :
    |(design n (2*d)).eval x-endpoints (design n (2*d)) d v|≤amount n (2*d)/2 := by
  have hh := clipped hx he
  have hu := endpoint_design hn h (a:=leftEnd d v) (b:=rightEnd d v) (le_max_left _ _) hh.1 hh.2 (min_le_left _ _) (clip_width _ _)
  rw [endpoints,abs_le]
  exact ⟨by linarith only [(abs_le.mp hu).1],by linarith only [(abs_le.mp hu).2]⟩

theorem response_formula (hn : 1≤n) (h : Eligible n (2*d)) :
    Responsive d (design n (2*d)) (endpoints (design n (2*d)) d) (amount n (2*d)/2) :=
  fun _ hx _ _ he => endpoint_bound hn h hx he

theorem halves (h : Responsive d p F A) : Budget p 1 (2*d) (2*A) := by
  intro x y hx hxy hy hw
  have hv : (x+y)/2∈Icc (0:ℝ) 1 := ⟨by linarith only [hx,hxy],by linarith only [hxy,hy]⟩
  have hx' := h x ⟨hx,hxy.trans hy⟩ _ hv
    (abs_le.mpr ⟨by linarith only [hw],by linarith only [hw,hxy]⟩)
  have hy' := h y ⟨hx.trans hxy,hy⟩ _ hv
    (abs_le.mpr ⟨by linarith only [hw,hxy],by linarith only [hw]⟩)
  rw [abs_le] at hx' hy' ⊢
  constructor <;> linarith only [hx'.1,hx'.2,hy'.1,hy'.2]

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.clipped
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.unclipped
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.clip_width
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.endpoint_bound
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.response_formula
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.halves
