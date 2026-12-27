import BuriedCoefficients

noncomputable section
namespace Kasumi.Buried.Extremal
open Polynomial Finset Set
open scoped Polynomial

variable {a : Range} {N : ℕ} {S T : Train a}
def inverse (S : Train a) := testSum S.points invPressure

theorem ratio_origin (S : Train a) :
    inverse S = (prodP S.points).coeff 1 / (prodP S.points).coeff 0 := by
  have hh := ratio_inverse S.points (fun p hp => strong (S.valid p hp))
  rw [inverse,←hh,ratio,←reverse_coeff _ _ le_rfl,Nat.sub_self]
  congr 1
  cases he : S.points.length with
  | zero =>
    rw [penultimate,coeff_eq_zero_of_natDegree_lt]
    rw [prod_degree,he]
    decide
  | succ n =>
    rw [penultimate,←reverse_coeff _ n (by omega),he,Nat.add_sub_cancel_left]

theorem inverse_eq (h : prodP S.points = prodP T.points) : inverse S = inverse T := by
  rw [ratio_origin,ratio_origin,h]

theorem apart (hs : S.points.length=N) (ht : T.points.length=N)
    (hm : Matches (N-1) S T) (hg : inverse T < inverse S) :
    ∃ d : ℝ, prodP S.points-prodP T.points = C d ∧ d ≠ 0 := by
  obtain ⟨d,hd⟩ := constant_difference hs ht hm
  refine ⟨d,hd,fun h => ?_⟩
  rw [h,C_0,sub_eq_zero] at hd
  exact hg.ne (inverse_eq hd).symm

theorem same_gap {U R : Finset ℝ} {V W : Train a} {l u : ℝ}
    (h : Tight N l u S.points T.points R)
    (k : Tight N l u V.points W.points U)
    (hg : inverse T < inverse S) (hg' : inverse W < inverse V) :
    inverse S-inverse T = inverse V-inverse W := by
  rcases permuted h k with h|h
  · rw [inverse_eq h.1,inverse_eq h.2]
  rw [inverse_eq h.1,inverse_eq h.2] at hg
  exact (not_le_of_gt hg hg'.le).elim

end Kasumi.Buried.Extremal
#print axioms Kasumi.Buried.Extremal.ratio_origin
#print axioms Kasumi.Buried.Extremal.inverse_eq
#print axioms Kasumi.Buried.Extremal.apart
#print axioms Kasumi.Buried.Extremal.same_gap
