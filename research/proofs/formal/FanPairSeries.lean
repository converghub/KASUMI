import FanPairChoice

/-! A measured-value-dependent finite series is sufficient even for unbounded rational readings. At zero target time the tail is exactly zero. -/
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
open BuriedFV (QInput Components Within QTerms asTerms closeSum qWindow validInput asRange)
variable {a : Range} (o : PairInput) (v : ℚ × ℚ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

variable (D B z : ℝ) (h : PairReady o a)

def qWeight :=
  8*(o.run.count+(qPressure o v+3*o.run.count)*qWindow o.run-(qPressure o v+o.run.count)/2)
def qExpense := |qWeight o v| *o.run.steps.sum/(1-o.run.steps.sum)
def qDegree := Nat.log 32 ⌈qExpense o v/qSlack o⌉₊+1
def qTail := qExpense o v/32^qDegree o v
def qFriction :=
  4*(qPressure o v+7*o.run.count)*o.run.steps.sum+
    qWeight o v*qSeries o.run.steps.sum (qDegree o v)

theorem rational_tail (c e : ℚ) (he : 0 < e) :
    (c:ℝ)/32^(Nat.log 32 ⌈c/e⌉₊+1) < (e:ℝ) := by
  have hp : (⌈c/e⌉₊:ℝ) < 32^(Nat.log 32 ⌈c/e⌉₊+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (b:=32) (by decide) ⌈c/e⌉₊
  have hh := (Nat.le_ceil ((c:ℝ)/(e:ℝ))).trans_lt (by
    rw [←Rat.cast_div,PressureScan.ceil_rational]
    exact hp : (⌈(c:ℝ)/(e:ℝ)⌉₊:ℝ) < 32^(Nat.log 32 ⌈c/e⌉₊+1))
  rw [div_lt_iff₀ (by exact_mod_cast he : 0 < (e:ℝ))] at hh
  exact (div_lt_iff₀ (by positivity)).mpr (hh.trans_eq (mul_comm ..))

include h
theorem input_weight : (qWeight o v:ℝ)=coefficient a o.run.count (qPressure o v) := by
  simp [qWeight,coefficient,input_window o h]

theorem tail_within : (qTail o v:ℝ) ≤ (qSlack o:ℝ) := by
  rcases (end_time h.schedule).1.eq_or_lt with ht|ht
  · have hv : o.run.steps.sum=0 := by
      have hh : (o.run.steps.sum:ℝ)=0 := (grid_sum _).trans ht.symm
      exact_mod_cast hh
    simp [qTail,qExpense,qSlack,qRisk,qSlope,hv]
  rw [qTail,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
  exact (rational_tail _ _ (slack_positive o h ht)).le

theorem drag_within :
    |predictedDrag a o.run.count (qPressure o v) (grid o.run.steps).sum
      (log (span (grid o.run.steps).sum))-(qFriction o v:ℝ)| ≤ (qSlack o:ℝ) := by
  have ht := end_time h.schedule
  rw [←grid_sum] at ht ⊢
  refine le_trans ?_ (tail_within o v h)
  simp only [predictedDrag,qFriction,qTail,qExpense]
  simp only [Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_abs,Rat.cast_sub,
    Rat.cast_ofNat,Rat.cast_pow,Rat.cast_one,Rat.cast_natCast]
  rw [←input_weight o v h,add_sub_add_left_eq_sub,←mul_sub,abs_mul]
  refine (mul_le_mul_of_nonneg_left (log_error _ _ ht) (abs_nonneg _)).trans_eq ?_
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.rational_tail
#print axioms Kasumi.Fan.input_weight
#print axioms Kasumi.Fan.tail_within
#print axioms Kasumi.Fan.drag_within
