import BuriedMinimaxOrder

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable (N : ℕ) (C B : ℝ) (hN : 0 < N)
include hN
theorem resonant (m k : ℕ) (hk : 0 < k) (h : m+k = N) :
    mixed N 0 C B m k - mixed N π C B m k = 2*N*(B/2)^m := by
  induction m generalizing k with
  | zero =>
    have he : k = N := by omega
    rw [he]
    simp [mixed,harmonic_end N _ hN]
    ring
  | succ m ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [raise_succ,raise_succ,mixed_invariant N 0 π C B m (j+1) (by omega),
      mixed_invariant N 0 π C B m j (by omega)]
    linear_combination B/2*ih (j+2) (by omega) (by omega)

theorem missing_moment :
    powers (grid N 0 C B) N - powers (grid N π C B) N = 4*N*(B/2)^N := by
  have he (φ : ℝ) : powers (grid N φ C B) N = mixed N φ C B N 0 := by
    rw [powers,grid_sum]
    simp [mixed,harmonic_zero]
  rw [he,he]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  conv_lhs => lhs; arg 5; rw [hm]
  conv_lhs => rhs; arg 5; rw [hm]
  rw [raise_zero,raise_zero,mixed_invariant N 0 π C B m 0 (by omega),
    show (B/2)^N=(B/2)^m*(B/2) by rw [hm,pow_succ]]
  linear_combination B*resonant N C B hN m 1 (by omega) (by omega)

end Kasumi.Buried
#print axioms Kasumi.Buried.resonant
#print axioms Kasumi.Buried.missing_moment
