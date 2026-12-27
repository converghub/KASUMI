import BuriedRisk

/-! The reciprocal orientation is a strict order on each matched family of multisets. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology


variable {a : Range} {S T : Train a} {N : ℕ}

theorem roots_exact (xs : List ℝ) :
    (prodP xs).roots=Multiset.map loc (xs : Multiset ℝ) := by
  induction xs with
  | nil => simp [prodP]
  | cons x xs ih =>
    rw [prodP,roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (prod_monic xs).ne_zero),
      roots_X_sub_C,ih]
    simp

theorem perm_of_eq {xs ys : List ℝ} (h : prodP xs=prodP ys) : xs.Perm ys := by
  have he := congrArg Polynomial.roots h
  rw [roots_exact,roots_exact] at he
  exact Multiset.coe_eq_coe.mp (Multiset.map_injective (f:=loc) (fun p q h => by
    unfold loc at h
    linarith) he)

theorem tests_eq {xs ys : List ℝ} (h : prodP xs=prodP ys) (f : ℝ → ℝ) :
    testSum xs f = testSum ys f :=
  ((perm_of_eq h).map f).sum_eq

theorem inv_pos (hx : 0<S.points.length) : 0 < inverse S := by
  unfold inverse
  generalize h : S.points = l at *
  cases l with
  | nil => simp at hx
  | cons p xs =>
    have hh : ∀ q ∈ p::xs, 1<q := fun q hq => strong (S.valid q (h ▸ hq))
    have hv := hh _ List.mem_cons_self
    change 0 < 1/(p+3)+testSum xs invPressure
    exact add_pos_of_pos_of_nonneg (by positivity)
      (inv_bounds xs fun q hq => hh q (List.mem_cons_of_mem _ hq)).1

theorem iff_prod (hn : 0<N) (hs : S.points.length=N) (ht : T.points.length=N)
    (hm : Matches (N-1) S T) : inverse S=inverse T ↔ prodP S.points=prodP T.points := by
  refine ⟨fun h => ?_,inverse_eq⟩
  have he := same_penultimate hn hs ht hm
  rw [←h] at he
  have hv := mul_left_cancel₀ (inv_pos (S:=S) (hs.symm ▸ hn)).ne' he
  ext k
  cases k with
  | zero =>
    simp only [product] at hv
    simpa only [Nat.sub_self] using ((reverse_coeff S.points _ le_rfl).trans
      (hv.trans (reverse_coeff T.points _ le_rfl).symm))
  | succ k => exact equal_coeff hs ht hm (Nat.succ_pos _)

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.roots_exact
#print axioms Kasumi.Buried.Moment.perm_of_eq
#print axioms Kasumi.Buried.Moment.tests_eq
#print axioms Kasumi.Buried.Moment.inv_pos
#print axioms Kasumi.Buried.Moment.iff_prod
