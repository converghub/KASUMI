import BuriedFVMoments

/-! Evaluate the two outer-layer integrals and all even and odd contributions of the two interior halves. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

open intervalIntegral
variable (b : ℝ → ℝ) (y r : ℝ) (i : I)

theorem layer (F : ℝ → ℝ) (c m n : ℝ) (P : ℝ → ℝ) (ht : 0 ≤ t) :
    edgeHalf D b y r t (sensor i F (quad c m n) P) =
    j i*(F (b y+s i*amp t)+quad c m n D - (m+2*n*D)*r/2+n*r^2/3) +
      (1+t)*P (j i) := by
  let G := fun x => quad c m n (D+thin t*(r*x-2*r))*thin t
  let C := F (b y+s i*amp t)*(j i*thin t)+P (j i)
  have hg : Continuous G := by unfold G quad; fun_prop
  have he :
      (fun x => sensor i F (quad c m n) P (value D b y (ambient r) t (r*x))) =
        fun x => C+j i*G x := by
    ext x
    simp only [sensor,value,state,ambient,Matrix.cons_val_zero,Matrix.cons_val_one,
      mul_one,add_zero,G,C]
    ring
  unfold edgeHalf sectionOf
  rw [he,integral_add intervalIntegrable_const
    ((continuous_const.mul hg).intervalIntegrable _ _),integral_const,smul_eq_mul,
    integral_const_mul]
  unfold C G
  rw [outer_integral c m n D r t ht,outer]
  linear_combination j i*F (b y+s i*amp t)*Buried.reciprocal ht

theorem symmetric_base (a : Range) (c m n C M N : ℝ) (P : ℝ → ℝ) (ht : 0 ≤ t) :
    base D b y α i (quad c m n) (quad C M N) P a t =
    2*j i*(quad c m n (b y)*load a+n*α^2*load a^3/3+
      (quad C M N D+N)*load a+quad c m n (b y+s i*amp t)+quad C M N D+N/3)+
      4*P (j i) := by
  rw [base,layer D b y 1 i _ _ _ _ _ ht,layer D b y (-1) i _ _ _ _ _ ht,
    halfBase,halfBase,core_integral,core_integral]
  unfold quad outer
  ring

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.layer
#print axioms Kasumi.BuriedFV.symmetric_base
