import InteractionDiamond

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

def curve (A n c d : ℝ) := A*d*(d-4*n)-c*(d+4*n)
def vertex (A n c : ℝ) := 4*A*n+c
def disc (A n c : ℝ) := (vertex A n c)^2+16*A*n*c
def rootLo (A n c : ℝ) := (vertex A n c-Real.sqrt (disc A n c))/(2*A)
def rootHi (A n c : ℝ) := (vertex A n c+Real.sqrt (disc A n c))/(2*A)

theorem square_le_iff (x d : ℝ) : x^2 ≤ d ↔ 0 ≤ d ∧ |x| ≤ Real.sqrt d := by
  constructor
  · intro h
    exact ⟨(sq_nonneg _).trans h,(Real.sqrt_sq_eq_abs x).symm.trans_le (Real.sqrt_le_sqrt h)⟩
  rintro ⟨hd,h⟩
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs,Real.sq_sqrt hd] at h₁

theorem le_square_iff (x d : ℝ) : d ≤ x^2 ↔ Real.sqrt d ≤ |x| := by
  constructor
  · intro h
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq_eq_abs x)
  intro h
  rcases le_total 0 d with hd|hd
  · have h₁ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt hd,sq_abs] at h₁
  exact hd.trans (sq_nonneg _)

theorem completed_square (A n c d : ℝ) :
    4*A*curve A n c d = (2*A*d-vertex A n c)^2 - disc A n c := by
  unfold curve disc vertex
  ring

variable {A : ℝ} (ha : 0 < A) (n c d : ℝ)
include ha
theorem curve_below : curve A n c d ≤ 0 ↔
    0 ≤ disc A n c ∧ d ∈ Icc (rootLo A n c) (rootHi A n c) := by
  rw [←mul_le_mul_iff_of_pos_left (by positivity : 0 < 4*A),mul_zero,completed_square,
    sub_nonpos,square_le_iff,abs_le,mem_Icc,rootLo,rootHi,
    div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  apply and_congr_right
  intro _
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem curve_above : 0 ≤ curve A n c d ↔ d ≤ rootLo A n c ∨ rootHi A n c ≤ d := by
  rw [←mul_le_mul_iff_of_pos_left (by positivity : 0 < 4*A),mul_zero,completed_square,
    sub_nonneg,le_square_iff,le_abs,rootLo,rootHi,
    le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> rintro (h|h)
  · right;linarith only [h]
  · left;linarith only [h]
  · right;linarith only [h]
  left;linarith only [h]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.square_le_iff
#print axioms Kasumi.Interaction.le_square_iff
#print axioms Kasumi.Interaction.completed_square
#print axioms Kasumi.Interaction.curve_below
#print axioms Kasumi.Interaction.curve_above
