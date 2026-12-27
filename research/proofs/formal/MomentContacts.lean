import MomentRolle

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {p : ℝ[X]} {U : Finset ℝ} {g : ℝ → ℝ}

theorem intersects_once (h : StrictAntiOn g (Ioo a.lo a.hi)) (hp : p.natDegree ≤ 0)
    (hv : ∀ z ∈ U, z ∈ Ioo a.lo a.hi ∧ g z=p.eval z) : U.card≤1 := by
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)] at hv
  simp only [eval_C] at hv
  exact Finset.card_le_one.mpr fun _ hu _ hw =>
    h.injOn (hv _ hu).1 (hv _ hw).1 ((hv _ hu).2.trans (hv _ hw).2.symm)

theorem intersects_twice (h : Strong a g) (hp : p.natDegree ≤ 1)
    (hv : ∀ z ∈ U, z ∈ Ioo a.lo a.hi ∧ g z=p.eval z) : U.card≤2 := by
  have hl (x : ℝ) : p.eval x=p.coeff 1*x+p.coeff 0 := by
    exact (congrArg (eval x) (eq_X_add_C_of_natDegree_le_one hp)).trans
      (by rw [eval_add,eval_mul,eval_C,eval_X,eval_C])
  rcases U.eq_empty_or_nonempty with rfl|hu
  · simp
  let l := U.min' hu
  let u := U.max' hu
  have hm := hv l (min'_mem _ _)
  have hn := hv u (max'_mem _ _)
  suffices U ⊆ {l,u} from (card_le_card this).trans card_le_two
  intro y hy
  by_contra he
  have h₁ : l<y := lt_of_le_of_ne (min'_le _ _ hy) fun eq => he (by simp [eq])
  have h₂ : y<u := lt_of_le_of_ne (le_max' _ _ hy) fun eq => he (by simp [eq])
  have hx := h l y u hm.1.1 h₁ h₂ hn.1.2
  rw [hm.2,hn.2,(hv y hy).2,hl,hl,hl] at hx
  linarith only [hx]

def Cap (a : Range) (D : Jet) (N r : ℕ) :=
  ∀ (p : ℝ[X]) (U : Finset ℝ), p.natDegree ≤ r →
    (∀ z ∈ U, z ∈ Ioo a.lo a.hi ∧ D (N-1) z=p.eval z) → U.card≤r+1

theorem anti_cap (h : StrictAntiOn (D (N-1)) (Ioo a.lo a.hi)) : Cap a D N 0 :=
  fun _ _ hp hv => intersects_once h hp hv

theorem strong_cap (h : Strong a (D (N-1))) : Cap a D N 1 :=
  fun _ _ hp hv => intersects_twice h hp hv

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.intersects_once
#print axioms Kasumi.Buried.Moment.intersects_twice
#print axioms Kasumi.Buried.Moment.anti_cap
#print axioms Kasumi.Buried.Moment.strong_cap
