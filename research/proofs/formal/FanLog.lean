import FanRaw

/-! Finite rational correction for the logarithm in cumulative friction. The small time window yields a geometric tail with ratio at most 1/32. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open Buried (Train)
open BuriedFV (Components Within QTerms asTerms qSteps)
open PressureScan (Data On T readQ course Accepted realRow)
variable {a : Range} (o : Data) (steps : List ℚ) (η : ℚ)
variable (α Λ : ℚ) (m : Option ℕ)

def qSeries (t : ℚ) (n : ℕ) := -∑ i ∈ range n, (-t)^(i+1)/(i+1)
def qCoefficient := 8*(o.n+(readQ o 1+3*o.n)*T o-(readQ o 1+o.n)/2)
def qCost := |qCoefficient o| *o.t/(1-o.t)
def qOrder := Nat.log 32 ⌈qCost o/(η/2)⌉₊+1
def qRemainder := qCost o/32^qOrder o η
def qDrag := 4*(readQ o 1+7*o.n)*o.t+qCoefficient o*qSeries o.t (qOrder o η)

theorem qSeries_cast (t : ℚ) (n : ℕ) :
    (qSeries t n : ℝ)= -∑ i ∈ range n, (-(t:ℝ))^(i+1)/((i:ℝ)+1) := by
  simp [qSeries]

theorem log_error (t : ℚ) (n : ℕ) (ht : (t:ℝ) ∈ Icc 0 (window a)) :
    |log (span (t:ℝ))-(qSeries t n : ℝ)| ≤ ((t:ℝ)/(1-t))/32^n := by
  have hp : (t:ℝ) < 1/32 := ht.2.trans_lt (window_lt a)
  have hh : |-(t:ℝ)| < 1 := by rw [abs_neg,abs_of_nonneg ht.1]; linarith only [hp]
  have hu := abs_log_sub_add_sum_range_le hh n
  rw [abs_neg,abs_of_nonneg ht.1,sub_neg_eq_add,add_comm,pow_succ] at hu
  rw [qSeries_cast,sub_neg_eq_add,span]
  refine hu.trans ?_
  have hv : (t:ℝ)^n ≤ (1/32:ℝ)^n := pow_le_pow_left₀ ht.1 hp.le n
  rw [div_pow,one_pow] at hv
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv ht.1)
    (by linarith only [hp] : (0:ℝ) ≤ 1-t)).trans_eq ?_
  ring

theorem coefficient_cast (h : On o a) :
    (qCoefficient o : ℝ)=coefficient a o.n (Buried.decode a o.s (realRow o.raw) 1) := by
  simp [qCoefficient,coefficient,PressureScan.read_exact o h,PressureScan.window_exact o h]

theorem drag_rational (h : On o a) (ht : (o.t:ℝ) ∈ Icc 0 (window a)) :
    |predictedDrag a o.n (Buried.decode a o.s (realRow o.raw) 1) o.t (log (span o.t))-
      (qDrag o η : ℝ)| ≤ (qRemainder o η:ℝ) := by
  simp only [predictedDrag,qDrag,qRemainder,qCost]
  push_cast
  rw [PressureScan.read_exact o h,←coefficient_cast o h,add_sub_add_left_eq_sub,
    ←mul_sub,abs_mul]
  refine (mul_le_mul_of_nonneg_left (log_error _ _ ht) (abs_nonneg _)).trans_eq ?_
  ring

theorem remainder_small (he : 0 < η) : (qRemainder o η : ℝ) < (η:ℝ)/2 := by
  have hv : (0:ℝ) < η/2 := by exact_mod_cast (half_pos he)
  have hp : (⌈qCost o/(η/2)⌉₊:ℝ) < 32^qOrder o η := by
    unfold qOrder
    exact_mod_cast Nat.lt_pow_succ_log_self (b:=32) (by decide) ⌈qCost o/(η/2)⌉₊
  have hh := (Nat.le_ceil ((qCost o:ℝ)/((η:ℝ)/2))).trans_lt (by
    rw [show (qCost o:ℝ)/((η:ℝ)/2)=(↑(qCost o/(η/2):ℚ):ℝ) by push_cast; rfl,
      PressureScan.ceil_rational]
    exact hp : (⌈(qCost o:ℝ)/((η:ℝ)/2)⌉₊:ℝ) < 32^qOrder o η)
  rw [div_lt_iff₀ hv] at hh
  simp only [qRemainder]
  push_cast
  exact (div_lt_iff₀ (by positivity)).mpr (hh.trans_eq (mul_comm ..))

end Kasumi.Fan
#print axioms Kasumi.Fan.qSeries_cast
#print axioms Kasumi.Fan.log_error
#print axioms Kasumi.Fan.coefficient_cast
#print axioms Kasumi.Fan.drag_rational
#print axioms Kasumi.Fan.remainder_small
