import BoxGradient

/-! The deficit in the pressure-balance constraint can be bounded through either physical channel. The smaller of the two maximal slopes controls the price. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

variable {l v : ℝ}


variable (H : Range P a b) (hi : inside l v P) (hl : 1<l) (hv : l≤v)

theorem free_bounds (C : Limits ℝ) :
    C.load.hi-C.load.lo≤2*free C ∧ C.heat.hi-C.heat.lo≤2*free C ∧
    C.work.hi-C.work.lo≤2*free C := by
  have hh : C.load.radius≤free C := le_max_left _ _
  have hs : C.heat.radius≤free C := le_max_of_le_right (le_max_left _ _)
  have hw : C.work.radius≤free C := le_max_of_le_right (le_max_right _ _)
  unfold Span.radius at hh hs hw
  exact ⟨by linarith only [hh],by linarith only [hs],by linarith only [hw]⟩

theorem price_bounds (l v : ℝ) :
    (1:ℝ)≤Ratio l v ∧ 2*(1+Speed l v)≤3*Ratio l v := by
  have hh : 2*(1+Speed l v)/3≤Ratio l v := le_max_right _ _
  exact ⟨le_max_left _ _,by linarith only [hh]⟩

include H hi hl
theorem boundaries :
    let la := total heat (flat P a)
    let lb := total heat (flat P b)
    let ha := total heat (pack P a)
    let hb := total heat (pack P b)
    (slope l*(b-a)≤lb-la ∧ lb-la≤slope v*(b-a)) ∧
      slope l*(b-a)≤hb-ha ∧ hb-ha≤slope v*(b-a) := by
  obtain ⟨x,y⟩ := both H (lower_endpoint H)
  obtain ⟨z,w⟩ := both H (upper_endpoint H)
  have hu := gradient hl (occupy hi x.1.1) (occupy hi z.1.1) (nested_level H.regular
    (interval H (lower_endpoint H)) (interval H (upper_endpoint H)) H.nonempty)
  have hh := gradient hl (occupy hi y.1.1) (occupy hi w.1.1) (nested P H.nonempty)
  rw [x.2,z.2] at hu
  rw [y.2,w.2] at hh
  exact ⟨hu,hh⟩

theorem projections :
    let C := envelope P a b
    C.heat.hi+C.work.hi-C.load.lo≤2*free C+Speed l v*(b-a) ∧
    C.load.hi-C.heat.lo-C.work.lo≤2*free C+Speed l v*(b-a) := by
  have hh := boundaries H hi hl
  obtain ⟨_,hs,hw⟩ := free_bounds (envelope P a b)
  simp only [envelope,balanced,segments,complementRange,Speed] at hs hw ⊢
  have h₁ := hh.1.1
  have h₂ := hh.1.2
  have h₃ := hh.2.1
  have h₄ := hh.2.2
  rcases le_total (slope v) (1-slope l) with h|h
  · rw [min_eq_left h]
    exact ⟨by linarith only [hw,h₄],by linarith only [hw,h₂]⟩
  rw [min_eq_right h]
  exact ⟨by linarith only [hs,h₁],by linarith only [hs,h₃]⟩

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.free_bounds
#print axioms Kasumi.PressureBox.price_bounds
#print axioms Kasumi.PressureBox.boundaries
#print axioms Kasumi.PressureBox.projections
