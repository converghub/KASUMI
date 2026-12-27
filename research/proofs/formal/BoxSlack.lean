import BoxSix

/-! The known friction term cannot be left as a free correction. If it is, a scalar sum check never increases the independent optimum. -/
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


theorem midpoint (he : Exact D u e) (hr : e.radius≤r) :
    Covers D u e.center r := by
  rw [coverage he]
  unfold Span.center
  unfold Span.radius at hr
  constructor <;> linarith only [hr]

def discrepancy (C : Limits ℝ) := C.load.center-C.heat.center-C.work.center

theorem discrepancy_bound (hp : Profile D u f 1 C) :
    |discrepancy C|≤free C := by
  have hh := limits hp
  have hs := (free_bounds C).2.1
  obtain ⟨p,hp₀,ep⟩ := hp.load.low
  obtain ⟨q,hq,eq⟩ := hp.load.high
  have hl := (hp.heat.encloses p hp₀).1
  have hw := (hp.work.encloses p hp₀).1
  have h₁ := (hp.heat.encloses q hq).2
  have h₂ := (hp.work.encloses q hq).2
  unfold discrepancy Span.center
  rw [abs_le]
  exact ⟨by linarith only [hh.1,hs,ep,hl,hw],by linarith only [hh.2,hs,eq,h₁,h₂]⟩

def slack (A : Buried.Range) (n : ℕ) (τ : List ℝ) (C : Limits ℝ) : Components :=
  { sheet A n τ C.load.center C.heat.center C.work.center with
    friction := n*(16*τ.sum)+4*τ.sum*discrepancy C }

theorem slack_closes (A : Buried.Range) (n : ℕ) (τ : List ℝ) (C : Limits ℝ) :
    closeSum (slack A n τ C)=n*changeU A predictor τ := by
  simp only [slack,sheet,closeSum,timeError,iterError,discrepancy];ring

include H
theorem slack_possible (ht : 0≤τ.sum) (h : 4*τ.sum*free (envelope P a b)≤R) :
    protects P a b A τ (slack A P.length τ (envelope P a b)) R := by
  let C := envelope P a b
  have hp := profile H
  have hc : Common (Domain P a b) List.sum (total heat) 1 C.load.center C.heat.center
      C.work.center (free C) :=
    ⟨midpoint hp.load (le_max_left _ _),midpoint hp.heat (le_max_of_le_right (le_max_left _ _)),
      midpoint hp.work (le_max_of_le_right (le_max_right _ _))⟩
  intro X hx
  have ok := repack A ht hc h X hx
  refine ⟨ok.work,ok.shock,?_,ok.space,ok.time,ok.iterate⟩
  simp only [physical,sheet,slack,sub_add_cancel_left,abs_neg,abs_mul,abs_of_nonneg
    (by positivity : 0≤4*τ.sum)]
  exact (mul_le_mul_of_nonneg_left (discrepancy_bound hp) (by positivity)).trans h

theorem bare_balance (ht : 0≤τ.sum) :
    (∃ u, closeSum u=P.length*changeU A predictor τ ∧ protects P a b A τ u R) ↔
    4*τ.sum*free (envelope P a b)≤R :=
  ⟨fun ⟨_,_,hh⟩ => (six_lower H ht hh).1,fun hr => ⟨_,slack_closes _ _ _ _,slack_possible H ht hr⟩⟩

theorem independent (ht : 0≤τ.sum) :
    (∃ u, protects P a b A τ u R) ↔ 4*τ.sum*free (envelope P a b)≤R :=
  ⟨fun ⟨_,hh⟩ => (six_lower H ht hh).1,fun hr => ⟨_,slack_possible H ht hr⟩⟩

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.midpoint
#print axioms Kasumi.PressureBox.discrepancy_bound
#print axioms Kasumi.PressureBox.slack_closes
#print axioms Kasumi.PressureBox.slack_possible
#print axioms Kasumi.PressureBox.bare_balance
#print axioms Kasumi.PressureBox.independent
