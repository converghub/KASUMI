import PressureWorkDictionary

/-! Nonnegative weights allow one-sided pairwise estimates. The exact identity also holds for signed affine weights. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable {I : Type*} [Fintype I] (x : I → Joint V E)

variable (a : Vec I) (h₁ : ∑ i, a i=1)

omit [Fintype V] in
include h₁ in
theorem bary_valid {u : Vec E} {p : Vec V} (hx : ∀ i, Carries g u p (x i)) :
    Carries g u p (synth x a) := by
  rw [Carries,synthesis,map_sum]
  simp only [map_smul,show ∀ i, load g (x i)=residual g u p from hx,
    ←sum_smul,h₁,one_smul]

theorem pair_sum (z : Joint V E) :
    pair g z (synth x a) = ∑ i, a i*pair g z (x i) := by
  simp only [synthesis,map_sum,map_smul,smul_eq_mul]

include h₁
theorem bary_row (z : Joint V E) :
    ∑ i, a i*square g (z-x i) = square g z-2*pair g z (synth x a)+
      ∑ i, a i*square g (x i) := by
  simp only [square_sub,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,←sum_mul,pair_sum]
  rw [h₁,one_mul,mul_sum]
  simp only [mul_left_comm]

theorem bary_energy :
    square g (synth x a) = (∑ i, a i*square g (x i)) -
      (∑ i, a i*∑ j, a j*square g (x i-x j))/2 := by
  have hh : ∀ i, ∑ j, a j*square g (x i-x j) = square g (x i)-
      2*pair g (synth x a) (x i)+∑ j, a j*square g (x j) := fun i => by
    rw [bary_row g x a h₁,pair_comm]
  simp only [hh,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  have he : ∑ i, a i*(2*pair g (synth x a) (x i)) = 2*square g (synth x a) := by
    rw [square,pair_sum,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [he,←sum_mul,h₁,one_mul]
  ring

theorem bary_cap {U : Vec I} {C : I → I → ℝ}
    (hn : ∀ i, 0 ≤ a i) (hu : ∀ i, square g (x i) ≤ U i)
    (hc : ∀ i j, C i j ≤ square g (x i-x j)) :
    square g (synth x a) ≤ (∑ i, a i*U i)-(∑ i, a i*∑ j, a j*C i j)/2 := by
  rw [bary_energy g x a h₁]
  refine sub_le_sub (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hu i) (hn i)))
    (div_le_div_of_nonneg_right (sum_le_sum ?_) zero_le_two)
  intro i _
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc i j) (hn j)) (hn i)

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.bary_valid
#print axioms Kasumi.PressureWork.pair_sum
#print axioms Kasumi.PressureWork.bary_row
#print axioms Kasumi.PressureWork.bary_energy
#print axioms Kasumi.PressureWork.bary_cap
