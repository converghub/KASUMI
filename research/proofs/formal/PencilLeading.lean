import BalancedSmall

/-! Matching a prefix of power sums is precisely matching the corresponding leading coefficients of the translated root polynomials. -/
noncomputable section
namespace Kasumi.Buried.Moment.Pencil
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

def leading (N K : ℕ) (P Q : ℝ[X]) :=
  ∀ k≤K, P.coeff (N-k)=Q.coeff (N-k)

theorem kth (hk : 0<k) (hm : Matches (k-1) S T) :
    k*(coeffs T.points k-coeffs S.points k)=orientation S T k := by
  have hw := last_entry hk hm
  rw [newton,newton] at hw
  unfold orientation
  linear_combination hw

theorem match_of_coeff (hs : S.points.length=T.points.length)
    (he : ∀ k≤K, coeffs S.points k=coeffs T.points k) : Matches K S T := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    rcases Nat.eq_zero_or_pos j with rfl|hj'
    · rw [zero_power,zero_power,hs]
    have hm : Matches (j-1) S T := fun i hi => ih i (by omega) (by omega)
    have h := kth hj' hm
    rw [he _ hj,sub_self,mul_zero,orientation,lastGap] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (by norm_num))

theorem coeff (S : Train a) (hs : S.points.length=N) (hk : k≤N) :
    (prodP S.points).coeff (N-k)=coeffs S.points k := by
  subst N
  exact reverse_coeff _ _ hk

theorem leading_iff (hs : S.points.length=N) (ht : T.points.length=N) (hk : K≤N) :
    leading N K (prodP S.points) (prodP T.points) ↔ Matches K S T := by
  constructor
  · intro h
    exact match_of_coeff (hs.trans ht.symm) (fun i hi =>
      (coeff S hs (hi.trans hk)).symm.trans ((h i hi).trans (coeff T ht (hi.trans hk))))
  intro h i hi
  rw [coeff S hs (hi.trans hk),coeff T ht (hi.trans hk),lower_coeffs h i hi]

end Kasumi.Buried.Moment.Pencil
#print axioms Kasumi.Buried.Moment.Pencil.kth
#print axioms Kasumi.Buried.Moment.Pencil.match_of_coeff
#print axioms Kasumi.Buried.Moment.Pencil.coeff
#print axioms Kasumi.Buried.Moment.Pencil.leading_iff
