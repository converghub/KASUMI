import BoxCenterQ

/-! An exact post-observation calculation. The numerical code never receives a true pressure vector. -/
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


variable {P₀ : List (Span ℚ)} {a₀ b₀ s₀ x₀ y₁ z₀ : ℚ}
variable {U : Limits ℚ} {T₀ : Jumps ℚ} {Z₀ : List ℚ}


structure Output where
  limits : Limits ℚ
  separate : ℚ
  radius : ℚ
  load : ℚ
  heat : ℚ
  work : ℚ

def run (P : List (Span ℚ)) (a b : ℚ) : Output :=
  let c := envelope P a b
  let r := coherent 1 c
  let x := pick 1 c r
  let y := contact 1 c r x (total heat (flat P x))
  ⟨c,free c,r,x,y,x-y⟩

def scaleOutput (o : Output) (A : Buried.Range) (n : ℕ) (τ : List ℝ) : Components :=
  sheet A n τ o.load o.heat o.work

theorem run_eq (P : List (Span ℚ)) (a b : ℚ) :
    ((run P a b).separate:ℝ)=free (envelope (boxes P) (a:ℝ) (b:ℝ)) ∧
    ((run P a b).radius:ℝ)=worst (boxes P) (a:ℝ) (b:ℝ) ∧
    ((run P a b).load:ℝ)=chooseLoad (boxes P) (a:ℝ) (b:ℝ) ∧
    ((run P a b).heat:ℝ)=chooseHeat (boxes P) (a:ℝ) (b:ℝ) ∧
    (run P a b).work=(run P a b).load-(run P a b).heat := by
  exact ⟨(freeQ _).trans (congrArg free (envelopeQ P a b)),worstQ P a b,
    chosenLoadQ P a b,chosenHeatQ P a b,rfl⟩

theorem run_realizes (hr : ready P₀ a₀ b₀=true) :
    let o := run P₀ a₀ b₀
    let S := Domain (boxes P₀) (a₀:ℝ) (b₀:ℝ)
    (∃ X∈S, X.sum=o.load ∧ total heat X=o.heat ∧ X.sum-total heat X=o.work) ∧
      Common S List.sum (total heat) 1 o.load o.heat o.work o.radius := by
  have h := (prepared _ _ _).mp hr
  obtain ⟨X,hX,hx,hy,hc⟩ := realizable h
  obtain ⟨_,er,ex,ey,ew⟩ := run_eq P₀ a₀ b₀
  simp only [er,ew,Rat.cast_sub,ex,ey]
  exact ⟨⟨X,hX,hx,hy,congrArg₂ (·-·) hx hy⟩,hc⟩

theorem physical_output (hr : ready P₀ a₀ b₀=true) (ht : 0≤τ.sum) :
    let o := run P₀ a₀ b₀
    let u := scaleOutput o A P₀.length τ
    protects (boxes P₀) (a₀:ℝ) (b₀:ℝ) A τ u (4*τ.sum*o.radius) ∧
      balancedSheet A P₀.length τ u := by
  have hw := run_realizes hr
  have hl : (boxes P₀).length=P₀.length := List.length_map _
  constructor
  · simpa only [hl] using repack A ht hw.2 le_rfl
  simp only [scaleOutput,(run_eq P₀ a₀ b₀).2.2.2.2,Rat.cast_sub]
  exact sheet_closes _ _ _ _ _

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.run_eq
#print axioms Kasumi.PressureBox.run_realizes
#print axioms Kasumi.PressureBox.physical_output
