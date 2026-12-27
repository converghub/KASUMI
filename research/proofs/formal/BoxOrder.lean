import BoxGuarantee

/-! Find the earliest certified order for a requested excess over the exact optimum. No monotonicity of the supplied enclosures is used. -/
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


def firstHit (f : ℕ → ℚ) (goal : ℚ) (cap : ℕ) : ℕ :=
  ((List.range cap).find? (fun n => decide (f n ≤ goal))).getD cap

theorem firstHit_ok (f : ℕ → ℚ) {goal : ℚ} (cap : ℕ) (hc : f cap≤goal) :
    let n := firstHit f goal cap
    n≤cap ∧ f n≤goal ∧ ∀ m, m<n → goal<f m := by
  unfold firstHit
  cases he : (List.range cap).find? (fun n => decide (f n ≤ goal)) with
  | none =>
    have hh := List.find?_eq_none.mp he
    exact ⟨le_rfl,hc,fun m hm => by simpa using hh m (List.mem_range.mpr hm)⟩
  | some n =>
    obtain ⟨h,i,hi,hi',hsmall⟩ := List.find?_eq_some_iff_getElem.mp he
    rw [List.getElem_range] at hi'
    subst i
    rw [List.length_range] at hi
    exact ⟨hi.le,of_decide_eq_true h,fun m hm => by simpa using hsmall m hm⟩

def costAt (q : QInput) (n : ℕ) := qUncertainty q (qHeat q n)
def budget (q : QInput) (a b : ℚ) (o : Output) (ε : ℚ) :=
  4*q.steps.sum*o.radius+ε-4*q.steps.sum*((b-a)/2)

def order (q : QInput) (a b : ℚ) (o : Output) (ε : ℚ) : ℕ :=
  let y := budget q a b o ε
  firstHit (costAt q) y (qDepth q (2*y))

theorem cost_enough (hv : validInput q₁=true) (h : 0<η₀) :
    costAt q₁ (qDepth q₁ (2*η₀))≤η₀ := by
  have hs : (0:ℚ)<2*η₀ := by positivity
  have hw := (report_verified (S:=0) (G:=0) hv hs).tolerance.2
  change costAt q₁ (qDepth q₁ (2*η₀))<2*η₀/2 at hw
  linarith only [hw]

theorem first_order (hv : validInput q₁=true)
    (h : 0<budget q₁ a₁ b₁ o η₀) :
    let n := order q₁ a₁ b₁ o η₀
    let y := budget q₁ a₁ b₁ o η₀
    n≤qDepth q₁ (2*y) ∧ costAt q₁ n≤y ∧ ∀ m, m<n → y<costAt q₁ m :=
  firstHit_ok _ _ (cost_enough q₁ hv h)

theorem goal_iff (h : 0≤η₀) :
    (issue q₁ a₁ b₁ o k).bound≤(issue q₁ a₁ b₁ o k).exactRisk+η₀ ↔
    costAt q₁ k≤budget q₁ a₁ b₁ o η₀ := by
  simp only [budget,costAt,issue,max_le_iff,and_iff_right (le_add_of_nonneg_right h),
    le_sub_iff_add_le,add_comm (qUncertainty _ _)]

include i
theorem extra_room (h : 0<η₀) : 0<budget q₁ a₁ b₁ (run P₁ a₁ b₁) η₀ := by
  have hc := (solver_cost _ _ _ _ i 0).2.1
  unfold budget
  rw [sub_pos]
  exact lt_of_le_of_lt hc (lt_add_of_pos_right _ h)

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.firstHit_ok
#print axioms Kasumi.PressureBox.cost_enough
#print axioms Kasumi.PressureBox.first_order
#print axioms Kasumi.PressureBox.goal_iff
#print axioms Kasumi.PressureBox.extra_room
