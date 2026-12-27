import BuriedCos

/-! A finite Poisson kernel identity. The last cosine term has weight one, including both phases of the alias. -/
noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable (r x : ℝ) (N : ℕ)
def denominator (r z : ℝ) := 1-2*r*z+r^2
def kernel : ℕ → ℝ
  | 0 => 0
  | n+1 => kernel n+r^n*harmonic x n+r^(n+1)*harmonic x (n+1)

theorem poisson :
    denominator r (cos x)*kernel r x N =
    (1-r^2)*(1-r^N*harmonic x N) +
      2*r^(N+1)*(cos x*harmonic x N-harmonic x (N+1)) := by
  induction N with
  | zero => simp [kernel,harmonic]
  | succ n ih =>
    rw [kernel]
    unfold denominator at *
    linear_combination ih + 2*r^(n+2)*adjacent x n

theorem harmonic_end (φ : ℝ) (hN : 0 < N) (j : ℕ) :
    harmonic (theta N φ j) N = cos φ := by
  rw [harmonic,rotate N φ hN,cos_add_nat_mul_two_pi]

theorem boundary (φ : ℝ) (hN : 0 < N) (hφ : sin φ = 0) (j : ℕ) :
    denominator r (cos (theta N φ j))*kernel r (theta N φ j) N =
      (1-r^2)*(1-r^N*cos φ) := by
  rw [poisson,harmonic_end N φ hN,harmonic,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
    rotate N φ hN,cos_add _ (theta N φ j),cos_add_nat_mul_two_pi,sin_add_nat_mul_two_pi,hφ]
  ring

end Kasumi.Buried
#print axioms Kasumi.Buried.poisson
#print axioms Kasumi.Buried.harmonic_end
#print axioms Kasumi.Buried.boundary
