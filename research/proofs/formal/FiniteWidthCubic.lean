import FiniteWidthSharp

/-! The cubic already needs the sharp threshold. A shorter increment can violate the exact fixed-step lower bound. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic

def cubicPotential (r : ℝ) : ℝ[X] :=
  X-C (4*r)*(X^2-X)+C (8*r^2)*(C (1/3)*X^3-C (1/2)*X^2+C (1/6)*X)

theorem cubic_jump (r : ℝ) : jump (cubicPotential r)=target 2 r := by
  rw [show (2:ℕ)=0+2 from rfl,target_recurrence,target_start,target_linear]
  apply Polynomial.funext
  intro x
  simp only [value_jump,cubicPotential,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_one]
  ring

theorem cubic_potential (r : ℝ) : potential 2 r=cubicPotential r := by
  obtain ⟨c,hc⟩ := uniquely ((equation 2 r).trans (cubic_jump r).symm)
  have hh := congrArg (eval (0:ℝ)) hc
  rw [anchored,eval_add,eval_C] at hh
  have he : c=0 := by simpa [cubicPotential] using hh.symm
  rwa [he,map_zero,add_zero] at hc

theorem cubic_chi (r : ℝ) : (threshold 2).eval r=1-4*r+4*r^2/3 := by
  rw [←endpoint,field,cubic_potential,cubicPotential]
  simp [derivative_mul,derivative_sub,derivative_add,derivative_pow]
  ring

theorem cubic_critical : Critical 2 ((3-√6)/2) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤6)
  have ht := Real.sqrt_nonneg (6:ℝ)
  have hc : cap 2 ((3-√6)/2) := by rw [cap];norm_num;nlinarith only [hs,ht]
  refine ⟨by nlinarith only [hs,ht],cap_clear le_rfl hc,?_⟩
  rw [cubic_chi]
  linarith only [hs]

theorem cubic_design (hd : d∈Ioo (0:ℝ) 1) (x : ℝ) :
    (design 2 d).eval x=x^3-3*x^2/2+(3+6*d-5*d^2)*x/8 := by
  have hu := hd.1
  have hv := sub_pos.mpr hd.2
  rw [design,eval_mul,eval_C,value_zoom,cubic_potential]
  simp only [cubicPotential,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,sign,amount,
    Lobe.lip,effective,ratio,Nat.cast_ofNat]
  field_simp
  ring

theorem cubic_failure :
    |(design 2 (1/3)).eval (1/4)-(design 2 (1/3)).eval 0|=35/576 ∧
    amount 2 (1/3:ℝ)<35/576 := by
  have hd : (1:ℝ)/3∈Ioo (0:ℝ) 1 := by constructor <;> norm_num
  rw [cubic_design hd,cubic_design hd]
  norm_num [amount,Lobe.lip,effective]

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.cubic_jump
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.cubic_potential
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.cubic_chi
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.cubic_critical
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.cubic_design
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.cubic_failure
