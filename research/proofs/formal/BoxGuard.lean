import BoxRational

/-! Clip the offset of the chosen load from the midpoint to the solver interval. This retains the time bound and cancels enough of the spatial offset. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

open BuriedFV BuriedFV.Method
variable {A : Buried.Range} {τ : List ℝ} {R : ℝ} {u₀ : Components}
variable (D₀ α₀ : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0 ≤ L i)
  (B₀ : ℝ → ℝ) (y₀ : ℝ)
variable (H : Range P a b) (hI : inside A.lo A.hi P) (hτ : Schedule A τ)


variable {E V η ρ : ℝ}

def tuneEnergy {A : Type} [LinearOrder A] [AddGroup A] (η x : A) := max (-η) (min η x)
def midpointSum (_P : List (Span K)) (a b t : K) := 4*t*((a+b)/2)
def offsetEnergy (P : List (Span K)) (a b t η : K) :=
  tuneEnergy η (4*t*chooseLoad P a b-midpointSum P a b t)
def robustRadius (P : List (Span K)) (a b t η : K) :=
  max (4*t*worst P a b) (4*t*((b-a)/2)+η)

theorem scalar_guard (hs : a≤x) (he : x≤b) (hh : 0≤η) (hw : a≤y) (hv : y≤b)
    (h₁ : x-a≤R) (h₂ : b-x≤R) (hr : (b-a)/2+η≤R) (hu : |z|≤η) :
    let δ := tuneEnergy η (x-(a+b)/2)
    |δ|≤η ∧ |z-δ|≤R ∧ |(x-y)+(z-δ)|≤R := by
  obtain ⟨h₃,h₄⟩ := abs_le.mp hu
  simp only [tuneEnergy,abs_le]
  rcases le_total (x-(a+b)/2) (-η) with h|h
  · rw [min_eq_right (h.trans (by linarith only [hh])),max_eq_left h]
    exact ⟨⟨le_rfl,by linarith only [hh]⟩,⟨by linarith only [hr,hs,he,hh,h₃],
      by linarith only [hr,hs,h,h₄]⟩,by linarith only [h₃,h₂,hv],by linarith only [hr,h₄,hw,h]⟩
  rcases le_total (x-(a+b)/2) η with h'|h'
  · rw [min_eq_right h',max_eq_right h]
    exact ⟨⟨h,h'⟩,⟨by linarith only [hr,he,h₃],by linarith only [hr,hs,h₄]⟩,
      by linarith only [hr,h₃,hv],by linarith only [hr,h₄,hw]⟩
  rw [min_eq_left h',max_eq_right (by linarith only [hh])]
  exact ⟨⟨by linarith only [hh],le_rfl⟩,⟨by linarith only [hr,he,h',h₃],
    by linarith only [hr,h₄,he,hs,hh]⟩,by linarith only [hr,h₃,hv,h'],by linarith only [h₄,h₁,hw]⟩

theorem interval_guard (H : Range P a b) (ht : 0≤t) (he : 0≤η)
    (hu : |z|≤η) (hy : y∈Icc a b) :
    let δ := offsetEnergy P a b t η
    let r := robustRadius P a b t η
    |δ|≤η ∧ |z-δ|≤r ∧ |4*t*(chooseLoad P a b-y)+(z-δ)|≤r := by
  have h := choose (profile H) (r:=worst P a b) le_rfl
  have hu₀ : chooseLoad P a b∈Icc a b := h.domain
  have hv : b-worst P a b≤chooseLoad P a b ∧ chooseLoad P a b≤a+worst P a b := h.guard
  have hp : 0≤4*t := by positivity
  have hi : 4*t*worst P a b≤robustRadius P a b t η := le_max_left _ _
  have hk : 4*t*((b-a)/2)+η≤robustRadius P a b t η := le_max_right _ _
  have hc := scalar_guard (mul_le_mul_of_nonneg_left hu₀.1 hp) (mul_le_mul_of_nonneg_left hu₀.2 hp)
    he (mul_le_mul_of_nonneg_left hy.1 hp) (mul_le_mul_of_nonneg_left hy.2 hp) (R:=robustRadius P a b t η)
    (by rw [←mul_sub];exact (mul_le_mul_of_nonneg_left (by linarith only [hv.2]) hp).trans hi)
    (by rw [←mul_sub];exact (mul_le_mul_of_nonneg_left (by linarith only [hv.1]) hp).trans hi)
    (by linarith only [hk]) hu
  rw [show (4*t*a+4*t*b)/2=midpointSum P a b t by unfold midpointSum;ring,←mul_sub] at hc
  exact hc

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.scalar_guard
#print axioms Kasumi.PressureBox.interval_guard
