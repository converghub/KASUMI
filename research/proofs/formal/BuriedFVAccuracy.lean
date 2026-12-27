import BuriedFVProduct
import BuriedFVSigns

/-! A finite degree for any requested absolute heat accuracy, without evaluating exp. -/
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
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

def lowExact (n : ℕ) (a : Range) (H : List ℝ) :=
  available a*(1-mult n 1 (increments a H))
def highExact (n : ℕ) (a : Range) (H : List ℝ) :=
  available a*(1-mult n 0 (increments a H))

def depth (a : Range) (η : ℝ) : ℕ := Nat.log 14 ⌈available a/η⌉₊

theorem enough (a : Range) {η : ℝ} (hη : 0 < η) :
    available a*(1/14)^(depth a η+1) < η := by
  have hh := Nat.lt_pow_succ_log_self (b:=14) (by decide) ⌈available a/η⌉₊
  have he : (⌈available a/η⌉₊:ℝ) < 14^(depth a η+1) := by
    unfold depth
    exact_mod_cast hh
  have hs := (Nat.le_ceil _).trans_lt he
  rw [div_lt_iff₀ hη] at hs
  rw [div_pow,one_pow,←mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)]
  exact hs.trans_eq (mul_comm _ _)

variable (n : ℕ) (w : Schedule a H)
include w
theorem bracket : changeExact a H.sum ∈ Icc (lowExact n a H) (highExact n a H) := by
  have he := product_cage n (small_increments w)
  have hp := (available_pos a).le
  rw [exact_scale,←increment_sum]
  exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_left he.right _) hp,
    mul_le_mul_of_nonneg_left (sub_le_sub_left he.left _) hp⟩

theorem refined :
    lowExact n a H ≤ lowExact (n+1) a H ∧ highExact (n+1) a H ≤ highExact n a H := by
  have he := product_nested n (small_increments w)
  have hp := (available_pos a).le
  exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_left he.2 _) hp,
    mul_le_mul_of_nonneg_left (sub_le_sub_left he.1 _) hp⟩

theorem spread_width :
    highExact n a H - lowExact n a H ≤ available a * P (increments a H) (n+1) ∧
    available a * P (increments a H) (n+1) ≤ available a * (1/14)^(n+1) := by
  have hs := small_increments w
  have hp := (available_pos a).le
  rw [highExact,lowExact,←mul_sub,sub_sub_sub_cancel_left]
  exact ⟨mul_le_mul_of_nonneg_left (product_width n hs) hp,
    mul_le_mul_of_nonneg_left ((Pbound hs n).trans
      (pow_le_pow_left₀ (List.sum_nonneg hs.nonneg) hs.upper _)) hp⟩

theorem requested_width {η : ℝ} (hη : 0 < η) :
    highExact (depth a η) a H - lowExact (depth a η) a H < η := by
  obtain ⟨hl,hu⟩ := spread_width (depth a η) w
  exact (hl.trans hu).trans_lt (enough a hη)

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.enough
#print axioms Kasumi.BuriedFV.bracket
#print axioms Kasumi.BuriedFV.refined
#print axioms Kasumi.BuriedFV.spread_width
#print axioms Kasumi.BuriedFV.requested_width
