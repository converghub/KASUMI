import LobeShift

/-! A monic degree n+1 measurement with small slope. The lower powers are recovered directly from the known history. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic.Lobe
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open Transfer
variable {s w r₀ : ℝ}
variable {v r : ℝ}
open PressureScan
variable {b δ τ R : ℚ}
open Transfer.Compact.Packet
variable (I : Input 0) (R₀ : ℚ)
variable {σ η : ℚ} {o : Ordering}
open Polynomial.Chebyshev
variable {p q : ℝ[X]}

def lip {K : Type} [_root_.Field K] (n : ℕ) : K := 2*(n+1:K)/4^n
def primitive (n : ℕ) (p : ℝ[X]) :=
  ∑ j∈Finset.range (n+1),Polynomial.C (p.coeff j/((j:ℝ)+1))*X^(j+1)
def profile (n : ℕ) := Polynomial.C (lip n : ℝ)*wave n
def decode (n : ℕ) := primitive n (profile n)

theorem lip_pos (n : ℕ) : 0<(lip n:ℝ) := by unfold lip;positivity

theorem coefficients (n : ℕ) (p : ℝ[X]) (i : ℕ) :
    (primitive n p).coeff (i+1)=if i≤n then p.coeff i/((i:ℝ)+1) else 0 := by
  simp only [primitive,finset_sum_coeff,coeff_C_mul_X_pow,Nat.succ.injEq]
  simp [Finset.sum_ite_eq,Finset.mem_range,Nat.lt_succ_iff]

theorem primitive_degree (n : ℕ) (p : ℝ[X]) : (primitive n p).natDegree≤n+1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  rintro (_|i) h
  · omega
  rw [coefficients,if_neg (by omega)]

theorem differentiated (hp : p.natDegree≤n) : derivative (primitive n p)=p := by
  ext i
  rw [coeff_derivative,coefficients]
  split
  · field_simp
  rw [coeff_eq_zero_of_natDegree_lt (p:=p) (by omega),zero_mul]

theorem slope (n : ℕ) : derivative (decode n)=profile n :=
  differentiated ((natDegree_C_mul_le ..).trans (width n))

theorem monic (hn : 1≤n) : (decode n).coeff (n+1)=1 := by
  rw [decode,coefficients,if_pos le_rfl,profile,coeff_C_mul,main_coeff hn,lip]
  field_simp

theorem derivative_bound (n : ℕ) (hx : x∈Icc (0:ℝ) 1) :
    |(derivative (decode n)).eval x|≤(lip n:ℝ) := by
  rw [slope,profile,eval_mul,eval_C,abs_mul,abs_of_pos (lip_pos n)]
  exact mul_le_of_le_one_right (lip_pos n).le (amplitude_one n hx)

theorem stability (n : ℕ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    |(decode n).eval x-(decode n).eval y|≤(lip n:ℝ)*|x-y| := by
  simp only [←Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => ((decode n).hasDerivAt z).differentiableAt)
    (fun z hz => by rw [((decode n).hasDerivAt z).deriv,Real.norm_eq_abs];exact derivative_bound n hz)
    (convex_Icc _ _) hy hx

end Kasumi.Buried.Moment.Higher.Optic.Lobe
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.lip_pos
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.coefficients
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.primitive_degree
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.differentiated
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.slope
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.monic
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.derivative_bound
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.stability
