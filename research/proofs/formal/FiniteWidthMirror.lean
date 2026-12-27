import FiniteWidthTriangular

/-! Orient the shifted Chebyshev wave to have positive left value. The variable r is width divided by the remaining length. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic

def sign (i : ℕ) := (-1:ℝ)^i
def mirror (n : ℕ) := C (sign n)*Lobe.wave n
def target (n : ℕ) (r : ℝ) := zoom (mirror n) r

theorem sign_pair (n : ℕ) : sign n*sign n=1 := by
  rw [sign,←mul_pow,neg_mul_neg,one_mul,one_pow]

theorem sign_next (n : ℕ) : sign (n+1)= -sign n := by
  rw [sign,pow_succ,mul_neg_one];rfl

theorem sign_abs (n : ℕ) : |sign n|=1 := by simp [sign]

theorem sign_cases (n : ℕ) : sign n=1 ∨ sign n= -1 := by
  have h : (sign n-1)*(sign n+1)=0 := by linarith [sign_pair n]
  rcases mul_eq_zero.mp h with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  exact Or.inr (by linarith)

theorem mirror_width (n : ℕ) : (mirror n).natDegree≤n :=
  (natDegree_C_mul_le ..).trans (Lobe.width n)

theorem target_width (n : ℕ) (r : ℝ) : (target n r).natDegree≤n :=
  zoom_width (mirror_width n) r

theorem target_top (hn : 1≤n) (r : ℝ) :
    (target n r).coeff n = sign n*(4^n/2)*r^n := by
  rw [target,zoom_coeff,mirror,coeff_C_mul,Lobe.main_coeff hn]

theorem target_cos (n : ℕ) {θ : ℝ} (h : r*x=(1-cos θ)/2) :
    (target n r).eval x = cos (n*θ) := by
  rw [target,value_zoom,mirror,eval_mul,eval_C,Lobe.oscillation,
    show 2*(r*x)-1=cos (π-θ) by rw [cos_pi_sub,h];ring,
    Polynomial.Chebyshev.T_real_cos,Int.cast_natCast,mul_sub,cos_nat_mul_pi_sub,
    ←mul_assoc,←show sign n=(-1:ℝ)^n from rfl,sign_pair,one_mul]

theorem target_bound (n : ℕ) (hx : r*x∈Icc (0:ℝ) 1) :
    |(target n r).eval x|≤1 := by
  rw [target,value_zoom,mirror,eval_mul,eval_C,abs_mul,sign_abs,one_mul]
  exact Lobe.amplitude_one n hx

theorem target_zero (n : ℕ) (r : ℝ) : (target n r).eval 0=1 := by
  simpa using target_cos (x:=0) (r:=r) n (θ:=0) (by simp)

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.sign_pair
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.sign_next
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.sign_abs
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.sign_cases
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.mirror_width
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.target_width
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.target_top
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.target_cos
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.target_bound
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.target_zero
