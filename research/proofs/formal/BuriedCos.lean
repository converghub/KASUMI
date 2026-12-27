import BuriedIdentify
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable (N : ℕ) (φ : ℝ)
def theta (j : ℕ) := (φ+j*(2*π))/N
def harmonic (x : ℝ) (m : ℕ) := cos (m*x)

theorem harmonic_zero (x : ℝ) : harmonic x 0 = 1 := by simp [harmonic]

theorem adjacent (x : ℝ) (n : ℕ) :
    harmonic x (n+2)+harmonic x n = 2*cos x*harmonic x (n+1) := by
  unfold harmonic
  push_cast
  rw [show (n+2:ℝ)*x = ((n:ℝ)+1)*x+x by ring,
    show (n:ℝ)*x = ((n:ℝ)+1)*x-x by ring,cos_add,cos_sub]
  ring

theorem step_sin (k j : ℕ) :
    let F := fun i => sin ((k:ℝ)*theta N φ i-(k:ℝ)*π/N)
    F (j+1)-F j = 2*sin (k*π/N)*harmonic (theta N φ j) k := by
  dsimp only
  have he : (k:ℝ)*theta N φ (j+1)-k*π/N = (k:ℝ)*theta N φ j+k*π/N := by
    unfold theta
    push_cast
    ring
  rw [he,sin_add,sin_sub,harmonic]
  ring

theorem rotate (hN : 0 < N) (j : ℕ) :
    N*theta N φ j = φ+j*(2*π) := by
  rw [theta,mul_div_cancel₀ _ (by positivity)]

theorem cancel (k : ℕ) (hk : 0 < k) (hm : k < N) :
    ∑ j ∈ range N, harmonic (theta N φ j) k = 0 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hk.trans hm
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hπ := Real.pi_pos
  have he : (k:ℝ)*π/N < π := (div_lt_iff₀ hn).mpr (by
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hm) hπ)
  have hs := sin_pos_of_pos_of_lt_pi (by positivity) he
  apply mul_left_cancel₀ (show 2*sin (k*π/N) ≠ 0 by positivity)
  rw [mul_sum,mul_zero]
  simp_rw [←step_sin]
  rw [sum_range_sub (fun i => sin ((k:ℝ)*theta N φ i-k*π/N)) N]
  rw [show (k:ℝ)*theta N φ N-k*π/N =
      ((k:ℝ)*theta N φ 0-k*π/N)+k*(2*π) by
    unfold theta
    push_cast
    field_simp
    ring,sin_add_nat_mul_two_pi,sub_self]

end Kasumi.Buried
#print axioms Kasumi.Buried.harmonic_zero
#print axioms Kasumi.Buried.adjacent
#print axioms Kasumi.Buried.step_sin
#print axioms Kasumi.Buried.rotate
#print axioms Kasumi.Buried.cancel
