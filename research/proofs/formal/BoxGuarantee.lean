import BoxDeviceCast

/-! Sharp for every issued enclosure and sound for the actual six observables at any series order. -/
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


theorem vary_zero (u : Components) : vary u 0=u := by
  simp [vary]

theorem genuine (hh : robust P a b A τ x t u₀ R)
    (hh₀ : |P.length*changeExact A τ.sum-x|≤t) :
    protects P a b A τ u₀ R := by
  intro X hx
  simpa only [atEnergy,sub_self,vary_zero] using hh X hx _ hh₀

theorem max_cost (x y z : ℚ) (he : 0≤z) (hv : y≤x) :
    0≤z ∧ y≤x ∧ x≤max x (y+z) ∧ max x (y+z)≤x+z ∧
    (max x (y+z)=x ↔ z≤x-y) := by
  refine ⟨he,hv,le_max_left _ _,max_le (le_add_of_nonneg_right he) (by linarith only [hv]),?_⟩
  rw [max_eq_left_iff]
  constructor <;> intro h <;> linarith only [h]

include i
theorem optimal_receipt :
    let o := receipt q₁ P₁ a₁ b₁ k
    let A := asRange q₁ i.valid
    let τ := qSteps q₁
    let P := boxes P₁
    let V : ℝ := midpointQ q₁ k
    let u := asTerms o.estimate
    compatible P a₁ b₁ A τ V o.solver u ∧ robust P a₁ b₁ A τ V o.solver u o.bound ∧
    (∀ v w, compatible P a₁ b₁ A τ V o.solver v → robust P a₁ b₁ A τ V o.solver v w → (o.bound:ℝ)≤w) ∧
    protects P a₁ b₁ A τ u o.bound ∧
    closeSum u = q₁.count*changeU A predictor τ := by
  let o := receipt q₁ P₁ a₁ b₁ k
  let A := asRange q₁ i.valid
  have he := roomQ q₁ i.valid k
  have he' : (0:ℝ)≤o.solver := (abs_nonneg _).trans he
  have ht := (allowed_time (qSchedule q₁ i.valid)).1
  have ha := adjusted_possible i.range A ht (midpointQ q₁ k) he'
  have hb := adjusted_bound i.range A ht (midpointQ q₁ k) he' le_rfl
  dsimp only
  rw [report_cast _ _ _ _ i,(boundQ q₁ P₁ a₁ b₁ k).1]
  refine ⟨ha,hb,fun _ _ hc hg => tube_lower i.range ht hc hg,genuine hb ?_,?_⟩
  · rw [i.n];exact he
  rw [adjusted_closes,i.n]

theorem six_device :
    let o := receipt q₁ P₁ a₁ b₁ k
    ∀ X (hx : X∈Domain (boxes P₁) (a₁:ℝ) (b₁:ℝ)),
      Within o.bound (exactTerms D₀ α₀ L hL B₀ y₀ (trainOf i.subs hx) (qSteps q₁))
        (asTerms o.estimate) :=
  (protects_iff D₀ α₀ L hL B₀ y₀ i.subs (qSchedule q₁ i.valid)).mp
    (optimal_receipt q₁ P₁ a₁ b₁ i k).2.2.2.1

theorem solver_cost :
    let o := receipt q₁ P₁ a₁ b₁ k
    0≤o.solver ∧ o.loadRisk≤o.exactRisk ∧
    o.exactRisk≤o.bound ∧ o.bound≤o.exactRisk+o.solver ∧
    (o.bound=o.exactRisk ↔ o.solver≤o.exactRisk-o.loadRisk) := by
  let o := receipt q₁ P₁ a₁ b₁ k
  have he : 0≤o.solver := by
    have hu : (0:ℝ)≤o.solver := (abs_nonneg _).trans (roomQ q₁ i.valid k)
    exact_mod_cast hu
  have ht := (allowed_time (qSchedule q₁ i.valid)).1
  have hv : o.loadRisk≤o.exactRisk := by
    have hh : (o.loadRisk:ℝ)≤o.exactRisk := by
      rw [(boundQ q₁ P₁ a₁ b₁ k).2.1,(boundQ q₁ P₁ a₁ b₁ k).2.2]
      exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (price_one i.range).1) (by positivity)
    exact_mod_cast hh
  exact max_cost o.exactRisk o.loadRisk o.solver he hv

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.vary_zero
#print axioms Kasumi.PressureBox.genuine
#print axioms Kasumi.PressureBox.max_cost
#print axioms Kasumi.PressureBox.optimal_receipt
#print axioms Kasumi.PressureBox.six_device
#print axioms Kasumi.PressureBox.solver_cost
