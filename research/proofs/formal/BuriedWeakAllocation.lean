import BuriedWeakAdaptive

/-! Closed minimax value for an arbitrary total number of local binary replies. The first s mod m sites get one extra bit. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

variable {m : ℕ} (P : Setup) (a : Range) (ξ : ℝ) (B : Rect) (i : I)
    (d : Fin m → ℕ) (u E : ℝ)

def quota (m s : ℕ) := fun k : Fin m => s/m + if k.val < s%m then 1 else 0

theorem quota_balanced (m s : ℕ) : balanced (quota m s) (s/m) := by
  intro k
  unfold quota
  split <;> simp

theorem quota_spent (hm : 0 < m) (s : ℕ) : (∑ k, quota m s k) = s := by
  let r : Fin m := ⟨s%m,Nat.mod_lt s hm⟩
  have he : Finset.univ.filter (fun k : Fin m => k.val < s%m) = Finset.Iio r := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio,Fin.lt_iff_val_lt_val]
    rfl
  simp only [quota,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,Finset.sum_boole,he,Fin.card_Iio,Nat.cast_id]
  exact Nat.div_add_mod s m

def optimalRadius (m s : ℕ) :=
  4*area B*u*(2*m-(s%m : ℕ) : ℝ)*(a.hi-a.lo)/(2:ℝ)^(s/m+1)

theorem optimal_formula (hm : 0 < m) (s : ℕ) :
    allocationRadius a B (quota m s) u = optimalRadius a B u m s := by
  have he : (∑ k, (quota m s k : ℝ)) = s := by exact_mod_cast quota_spent hm s
  have hs : (m:ℝ)*(↑(s/m : ℕ):ℝ) + (↑(s%m : ℕ):ℝ) = s := by exact_mod_cast Nat.div_add_mod s m
  simp only [allocationRadius,sumWidth,one_width a _ (quota_balanced m s),
    ←Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,he]
  rw [show (m:ℝ)*((s/m : ℕ)+2:ℝ)-s=2*m-(s%m : ℕ) by linarith]
  unfold optimalRadius resolution
  ring

theorem bit_budget_minimax {u : ℝ} (hc : Continuous P.b) (hu : u ∈ times a)
    (hm : 0 < m) (s : ℕ) :
    IsLeast (adaptiveRisk P a ξ B u E m s) (optimalRadius a B u m s) := by
  have he := adaptive_minimax P a ξ B _ E hc hu (quota_balanced m s)
  rwa [quota_spent hm,optimal_formula a B u hm] at he

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.quota_balanced
#print axioms Kasumi.BuriedWeak.quota_spent
#print axioms Kasumi.BuriedWeak.optimal_formula
#print axioms Kasumi.BuriedWeak.bit_budget_minimax
