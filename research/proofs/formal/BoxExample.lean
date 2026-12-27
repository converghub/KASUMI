import BoxDeviceCast

/-! A strict penalty with just two pressure channels, and an explicit invalid use of the fast ordering rule. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i₀ j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

open BuriedFV BuriedFV.Method
variable {A : Buried.Range} {τ : List ℝ} {R : ℝ} {u₀ : Components}
variable (D₀ α₀ : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0 ≤ L i)
  (B₀ : ℝ → ℝ) (y₀ : ℝ)
variable (H : Range P a b) (hI : inside A.lo A.hi P) (hτ : Schedule A τ)


variable {P₀ : List (Span ℚ)} {a₀ b₀ s₀ x₀ y₁ z₀ : ℚ}
variable {U : Limits ℚ} {T₀ : Jumps ℚ} {Z₀ : List ℚ}


variable {q₀ : QInput} {η₀ : ℚ} {o : Output}


variable (q₁ : QInput) (P₁ : List (Span ℚ)) (a₁ b₁ : ℚ)
variable (i : Issuable q₁ P₁ a₁ b₁) (k : ℕ)


def pairQ : List (Span ℚ) := [⟨2,5/2⟩,⟨13/2,7⟩]
def sample := run pairQ (69/8) 9
def trialQ : QInput := ⟨2,7,[1/128],2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem sample_values : permitted trialQ pairQ (69/8) 9=true ∧
    sample.separate=3/16 ∧ sample.radius=1621/8360 ∧
    sample.load=73726/8360 ∧ sample.heat=30147/8360 ∧ sample.work=43579/8360 ∧
    sample.limits.heat.lo=21383/6232 ∧ sample.limits.heat.hi=19/5 ∧
    sample.limits.work.lo=1978/385 ∧ sample.limits.work.hi=1130/209 := by
  have hev : sortedEvents pairQ=events pairQ := by
    apply List.mergeSort_of_sorted
    decide +kernel
  simp only [sample,run,envelope,balanced,segments,complementRange,flat,solve,hev]
  decide +kernel

theorem sharp_sample :
    free (envelope (boxes pairQ) (69/8) 9)=3/16 ∧
    worst (boxes pairQ) (69/8) 9=1621/8360 ∧
    (physicalCenter (Domain (boxes pairQ) (69/8) 9) heat 1 r ↔ 1621/8360≤r) := by
  have hh := (permit _ _ _ _).mp sample_values.1
  have he := hh.range
  have ht := run_eq pairQ (69/8) 9
  have hf : ((sample.separate:ℚ):ℝ)=_ := ht.1
  have hr : ((sample.radius:ℚ):ℝ)=_ := ht.2.1
  rw [sample_values.2.1] at hf
  rw [sample_values.2.2.1] at hr
  norm_num at he hf hr
  exact ⟨hf.symm,hr.symm,by rw [actual_optimum he,hr]⟩

theorem crossing_intervals :
    let P : List (Span ℚ) := [⟨2,5⟩,⟨3,4⟩]
    ready P 8 8=false ∧ pack P 8=[4,4] ∧
      total heat (pack P 8)=18/7 ∧ total heat [5,(3:ℚ)]=8/3 ∧ (18/7:ℚ)<8/3 := by
  decide +kernel

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.sample_values
#print axioms Kasumi.PressureBox.sharp_sample
#print axioms Kasumi.PressureBox.crossing_intervals
