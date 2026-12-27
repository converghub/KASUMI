import OpticMinor

/-! The order sequence has strictly decreasing positive ratios from its first nonzero degree onward. At most two adjacent degrees tie. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}

theorem positive_minor (hn : 2≤N) (hi : i<N) (hk : i≤k) :
    0<det (U N k) (U N (k+1)) i (i+1) := by
  induction k generalizing i with
  | zero =>
    obtain rfl : i=0 := by omega
    have h₀ : 0<U N 0 0 := by rw [U,Nat.cast_zero,home];positivity
    have h₁ : U N 0 1=0 := by rw [U,silent (by decide) (by omega),Nat.cast_zero]
    have h₂ : 0<U N 1 1 := by
      rw [middle N 0 (by decide : 0<1),Nat.sub_self]
      have hh := nonneg N 0 2
      rw [h₁]
      positivity
    rw [det,h₁,mul_zero,sub_zero]
    exact mul_pos h₀ h₂
  | succ k ih =>
    apply lt_of_lt_of_le _ (adjacent_time hi k)
    by_cases he : i=0
    · subst i
      have hs := ih (i:=0) hi (by omega)
      rw [leftMass,rightMass,if_pos rfl,if_neg (by omega : 0+1≠N)]
      linarith only [hs]
    have hg := ih (i:=i-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (show 1≤ i by omega)] at hg
    have hs := ordered N k i (i+1) (by omega) hi
    rw [leftMass,rightMass,if_neg he]
    split <;> linarith only [hg,hs]

theorem strict_log (hn : 2≤N) (hk : N≤k+1) :
    coefficient N k*coefficient N (k+2)<coefficient N (k+1)^2 := by
  have he := positive_minor hn (i:=N-1) (by omega) (k:=k) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤N)] at he
  have hh : U N k N*U N (k+2) N<U N (k+1) N^2 := by
    rw [←sub_pos,successive (by omega : 0<N)]
    positivity
  simp only [antipode] at hh
  exact_mod_cast hh

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.positive_minor
#print axioms Kasumi.Buried.Moment.Higher.Optic.strict_log
