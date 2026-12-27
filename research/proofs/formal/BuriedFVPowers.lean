import BuriedFVLocalBound

/-! Positive power sums of the dimensionless increments and the mixed-moment Cauchy bound used to control products of small corrections. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

structure Small (X : List ℝ) : Prop where
  nonneg : ∀ x ∈ X, 0 ≤ x
  upper : X.sum ≤ 1/14

def P (X : List ℝ) (n : ℕ) := (X.map fun x => x^n).sum

variable {X : List ℝ} {x : ℝ}

theorem point (w : Small X) (hx : x ∈ X) : x ≤ 1/14 :=
  (List.single_le_sum w.nonneg _ hx).trans w.upper

theorem drop_head (w : Small (x::X)) : Small X := by
  have hh := w.upper
  rw [List.sum_cons] at hh
  exact ⟨fun _ h => w.nonneg _ (List.mem_cons_of_mem _ h),
    by linarith only [hh,w.nonneg _ List.mem_cons_self]⟩

theorem Pcons (x : ℝ) (X : List ℝ) (n : ℕ) : P (x::X) n = x^n+P X n := by simp [P]
theorem Pone (X : List ℝ) : P X 1 = X.sum := by simp [P]

variable (w : Small X)
include w
theorem Pnonneg (n : ℕ) : 0 ≤ P X n :=
  List.sum_nonneg (List.forall_mem_map.mpr fun x hx => pow_nonneg (w.nonneg x hx) _)

theorem Ppos (n : ℕ) (ht : 0 < X.sum) : 0 < P X n := by
  induction X with
  | nil => simp at ht
  | cons x X ih =>
    have hw := drop_head w
    rw [Pcons]
    rcases (w.nonneg _ List.mem_cons_self).eq_or_lt with hx|hx
    · subst x
      simp only [List.sum_cons,zero_add] at ht
      exact add_pos_of_nonneg_of_pos (by positivity) (ih hw ht)
    exact add_pos_of_pos_of_nonneg (pow_pos hx _) (Pnonneg hw _)

theorem Pnext (n : ℕ) : P X (n+1) ≤ X.sum*P X n := by
  unfold P
  rw [←List.sum_map_mul_left]
  refine List.sum_le_sum fun x hx => ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (List.single_le_sum w.nonneg _ hx)
    (pow_nonneg (w.nonneg _ hx) _)

theorem Pbound (n : ℕ) : P X (n+1) ≤ X.sum^(n+1) := by
  induction n with
  | zero => simp [Pone]
  | succ n ih =>
    apply (Pnext w (n+1)).trans
    rw [pow_succ' _ (n+1)]
    exact mul_le_mul_of_nonneg_left ih (List.sum_nonneg w.nonneg)

theorem Pcauchy (n : ℕ) : (P X (n+1))^2 ≤ X.sum*P X (2*n+1) := by
  induction X with
  | nil => simp [P]
  | cons x X ih =>
    have hv := ih (drop_head w)
    have hx := w.nonneg _ List.mem_cons_self
    have hu : 2*x^(n+1)*P X (n+1) ≤ x*P X (2*n+1)+x^(2*n+1)*P X 1 := by
      unfold P
      rw [←List.sum_map_mul_left,←List.sum_map_mul_left,←List.sum_map_mul_left,
        ←List.sum_map_add]
      refine List.sum_le_sum fun y hy => ?_
      have hh := mul_nonneg (mul_nonneg hx ((drop_head w).nonneg y hy))
        (sq_nonneg (x^n-y^n))
      simp only [pow_succ,pow_mul',pow_one]
      linarith only [hh]
    rw [Pone] at hu
    rw [Pcons,Pcons,List.sum_cons]
    simp only [pow_succ,pow_mul',pow_one] at hu ⊢
    linarith only [hu,hv]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.point
#print axioms Kasumi.BuriedFV.drop_head
#print axioms Kasumi.BuriedFV.Pcons
#print axioms Kasumi.BuriedFV.Pone
#print axioms Kasumi.BuriedFV.Pnonneg
#print axioms Kasumi.BuriedFV.Ppos
#print axioms Kasumi.BuriedFV.Pnext
#print axioms Kasumi.BuriedFV.Pbound
#print axioms Kasumi.BuriedFV.Pcauchy
