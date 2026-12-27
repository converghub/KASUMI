import InteractionRows
import InteractionQuadratic

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

open BuriedFV (lower_admits upper_admits copies copied_sum)
variable {l h q r : ℝ} {k m N : ℕ}
variable (s : Instant a) {v : Channels} {d : ℝ}
variable {c : Channels} {e z : ℝ}

def baseContrast (a : Range) (k m : ℕ) :=
  2*(k*rate a.hi+m*rate a.lo)-fixedExcess a k m

theorem reduced_quadratic {n d : ℝ} (hn : 0 < n) (hd : 0 < d+4*n) (A c : ℝ) :
    (2*(A*(n*rate (1+d/n)))-A*d-c)*(d+4*n)=curve A n c d := by
  have he : 1+d/n+3=(d+4*n)/n := by field_simp;ring
  rw [rate,he,add_sub_cancel_left,curve]
  field_simp
  ring

theorem row_positive (h : admissibleRow a N k m d) :
    0 < d+4*N ∧ 0 < d-fixedExcess a k m+4 := by
  have hm := h.2
  have hh := strong hm
  unfold remainderP at hh
  have he : 0 ≤ fixedExcess a k m :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (a.strong.le.trans a.valid)))
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr a.strong.le))
  constructor <;> linarith only [hh,he,Nat.cast_nonneg (α:=ℝ) N]

theorem low_parabola (h : admissibleRow a N k m d) :
    2*lowShare s N d-spreadScale s*d ≤ z ↔ curve (spreadScale s) N z d ≤ 0 := by
  have hn : 0 < (N:ℝ) := by rw [h.1]; positivity
  have hd := (row_positive h).1
  rw [←sub_nonpos,←mul_le_mul_iff_of_pos_right hd,zero_mul,lowShare,reduced_quadratic hn hd]

theorem high_parabola (h : admissibleRow a N k m d) :
    z ≤ 2*highShare s k m d-spreadScale s*d ↔
    0 ≤ curve (spreadScale s) 1 (z-spreadScale s*baseContrast a k m) (d-fixedExcess a k m) := by
  have hd := (row_positive h).2
  have h₀ : 0 < d-fixedExcess a k m + 4*1 := by simpa using hd
  rw [←sub_nonneg,←mul_le_mul_iff_of_pos_right h₀,zero_mul,←reduced_quadratic zero_lt_one h₀]
  have he : 1+(d-fixedExcess a k m)/1 = remainderP a k m d := by unfold remainderP;ring
  rw [he,highShare,reducedTotal,baseContrast]
  ring

end Kasumi.Interaction
#print axioms Kasumi.Interaction.reduced_quadratic
#print axioms Kasumi.Interaction.row_positive
#print axioms Kasumi.Interaction.low_parabola
#print axioms Kasumi.Interaction.high_parabola
