import FiniteWidthEnclosure

/-! Reflection of the discrete primitive at the two ends of the physical interval. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

def edge (r : ℝ) := 1/r+1

def flipped (n : ℕ) (r : ℝ) := C (-sign n)*(potential n r).comp (C (edge r)-X)

theorem gate_flip (hn : 1≤n) (hi : i≤n) :
    gate n (n-i)=1-gate n i := by
  have h : angle n (n-i:ℕ) = π-angle n i := by
    rw [angle,angle,Nat.cast_sub hi]
    field_simp
    ring
  rw [gate,gate,h,cos_pi_sub]
  ring

theorem node_flip (hn : 1≤n) (hi : i≤n) (r : ℝ) :
    node n r (n-i)=1/r-node n r i := by
  rw [node,node,gate_flip hn hi,sub_div]

theorem target_flip (hr : 0<r) (n : ℕ) (x : ℝ) :
    (target n r).eval (1/r-x)=sign n*(target n r).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [target_start,sign]
  | one =>
    simp [target_linear,sign]
    field_simp
    ring
  | more n h₁ h₂ =>
    rw [target_recurrence]
    simp only [eval_mul,eval_sub,eval_C,eval_X,h₁,h₂,sign_next]
    rw [show 2-4*r*(1/r-x)= -(2-4*r*x) by field_simp;ring]
    ring

theorem flipped_jump (hr : 0<r) (n : ℕ) :
    jump (flipped n r)=jump (potential n r) := by
  apply Polynomial.funext
  intro x
  have hs := value_jump (potential n r) (1/r-x)
  rw [equation,target_flip hr] at hs
  rw [value_jump,equation,flipped]
  simp only [eval_mul,eval_C,eval_comp,eval_sub,eval_X,edge]
  rw [show 1/r+1-(x+1)=1/r-x by ring,show 1/r+1-x=1/r-x+1 by ring,
    show -(sign n)*(potential n r).eval (1/r-x) -
      -(sign n)*(potential n r).eval (1/r-x+1)=sign n*((potential n r).eval (1/r-x+1)-
        (potential n r).eval (1/r-x)) by ring,←hs,←mul_assoc,sign_pair,one_mul]

theorem field_flip (hr : 0<r) (n : ℕ) (x : ℝ) :
    (field n r).eval x = sign n*(field n r).eval (edge r-x) := by
  obtain ⟨c,hc⟩ := uniquely (flipped_jump hr n)
  have hd := congrArg derivative hc
  rw [derivative_add,derivative_C,add_zero,flipped,derivative_mul,derivative_C,zero_mul,
    zero_add,derivative_comp,derivative_sub,derivative_C,derivative_X] at hd
  rw [field]
  conv_lhs => rw [←hd]
  simp only [eval_mul,eval_C,eval_comp,eval_sub,eval_X,eval_one,eval_zero]
  ring

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.gate_flip
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.node_flip
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.target_flip
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.flipped_jump
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.field_flip
