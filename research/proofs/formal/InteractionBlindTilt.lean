import InteractionBlindRows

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

variable (G : Blind) (s : Instant a) {k m N : ℕ} {v : Channels} {d z : ℝ}

def leading := 1-cutSlope G (firstCut G)
def linear (a : Range) (k m : ℕ) :=
  4*(1+cutSlope G (firstCut G))-baseContrast a k m+cutSlope G (firstCut G)*fixedExcess a k m
def constantTerm (a : Range) (k m : ℕ) :=
  4*(baseContrast a k m-cutSlope G (firstCut G)*fixedExcess a k m)
def angleLeft (A B C : ℝ) := (B-Real.sqrt (B^2-4*A*C))/(2*A)
def angleRight (A B C : ℝ) := (B+Real.sqrt (B^2-4*A*C))/(2*A)
def angledLo (a : Range) (k m : ℕ) :=
  fixedExcess a k m + angleLeft (leading G) (linear G a k m) (constantTerm G a k m)
def angledHi (a : Range) (k m : ℕ) :=
  fixedExcess a k m + angleRight (leading G) (linear G a k m) (constantTerm G a k m)

theorem leading_pos (hc : 0 < G.c.2+G.e) : 0 < leading G := by
  have he : firstCut G < together G.c+G.e := by
    unfold firstCut together contrast
    linarith only [hc]
  rw [leading,sub_pos,cutSlope,max_lt_iff]
  refine ⟨by norm_num,?_⟩
  split_ifs with h h'
  · rwa [div_lt_one G.live]
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) h'.le).trans_lt zero_lt_one
  norm_num

theorem quadratic_above {A : ℝ} (ha : 0 < A) (B C z : ℝ) :
    0 ≤ A*z^2-B*z+C ↔ z ≤ angleLeft A B C ∨ angleRight A B C ≤ z := by
  have e : 4*A*(A*z^2-B*z+C)=(2*A*z-B)^2-(B^2-4*A*C) := by ring
  rw [←mul_le_mul_iff_of_pos_left (by positivity : 0 < 4*A),mul_zero,e,
    sub_nonneg,le_square_iff,le_abs,angleLeft,angleRight,
    le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> rintro (h|h)
  · right;linarith only [h]
  · left;linarith only [h]
  · right;linarith only [h]
  left;linarith only [h]

theorem tilted_exclusion (hc : 0 < G.c.2+G.e) (h : admissibleRow a N k m d) :
    cutSlope G (firstCut G)*(spreadScale s*d) ≤ 2*highShare s k m d-spreadScale s*d ↔
    d ≤ angledLo G a k m ∨ angledHi G a k m ≤ d := by
  let z := d-fixedExcess a k m
  have e : curve (spreadScale s) 1
      (cutSlope G (firstCut G)*(spreadScale s*d)-spreadScale s*baseContrast a k m) z =
      spreadScale s*(leading G*z^2-linear G a k m*z+constantTerm G a k m) := by
    unfold curve leading linear constantTerm z
    ring
  rw [high_parabola s h,e,←mul_zero (spreadScale s),mul_le_mul_iff_of_pos_left (scale_positive s),
    quadratic_above (leading_pos G hc),angledLo,angledHi]
  simp only [z,sub_le_iff_le_add,le_sub_iff_add_le,add_comm (fixedExcess a k m)]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.leading_pos
#print axioms Kasumi.Interaction.quadratic_above
#print axioms Kasumi.Interaction.tilted_exclusion
