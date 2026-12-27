import OpticStrict

/-! Normalized floor powers have adjacent switching pressures which are rational even when the requested worst-case width has an irrational preimage. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}

def visibility (N k : ℕ) (x : ℝ) := (coefficient N k:ℝ)*(x/4)^k
def breakAt (N k : ℕ) : ℚ := 4*(coefficient N k:ℚ)/coefficient N (k+1)

theorem seen (hn : 0<N) (hk : N≤k) (hx : 0<x) : 0<visibility N k x := by
  have hc := positive_coefficient hn hk
  unfold visibility;positivity

theorem budget (N k : ℕ) (hx : 0≤x) : visibility N k x≤2*N*x^k := by
  have he : (coefficient N k:ℝ)≤2*N*4^k := by
    have hs := crude N k N
    rw [target] at hs
    exact_mod_cast hs
  apply (mul_le_mul_of_nonneg_right he (by positivity : 0≤(x/4)^k)).trans_eq
  rw [div_pow];field_simp;ring

theorem threshold_pos (hn : 0<N) (hk : N≤k) : 0<breakAt N k := by
  have he := positive_coefficient hn hk
  have hh := positive_coefficient hn (by omega : N≤k+1)
  unfold breakAt;positivity

theorem declining (hn : 0<N) (hk : N≤k) (hx : 0<x) :
    visibility N (k+1) x≤visibility N k x ↔ x≤(breakAt N k:ℝ) := by
  have hh := positive_coefficient hn (by omega : N≤k+1)
  have hp : 0<(coefficient N (k+1):ℝ) := Nat.cast_pos.mpr hh
  rw [visibility,visibility,pow_succ',←mul_assoc,
    mul_le_mul_iff_of_pos_right (by positivity : 0<(x/4)^k),breakAt,Rat.cast_div,Rat.cast_mul,
    Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_natCast,le_div_iff₀ hp]
  constructor <;> intro he <;> linarith only [he]

theorem growing (hn : 0<N) (hk : N≤k) (hx : 0<x) :
    visibility N k x≤visibility N (k+1) x ↔ (breakAt N k:ℝ)≤x := by
  have hp : 0<(coefficient N (k+1):ℝ) := Nat.cast_pos.mpr (positive_coefficient hn (by omega))
  rw [visibility,visibility,pow_succ',←mul_assoc,
    mul_le_mul_iff_of_pos_right (by positivity : 0<(x/4)^k),breakAt,Rat.cast_div,Rat.cast_mul,
    Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_natCast,div_le_iff₀ hp]
  constructor <;> intro he <;> linarith only [he]

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.seen
#print axioms Kasumi.Buried.Moment.Higher.Optic.budget
#print axioms Kasumi.Buried.Moment.Higher.Optic.threshold_pos
#print axioms Kasumi.Buried.Moment.Higher.Optic.declining
#print axioms Kasumi.Buried.Moment.Higher.Optic.growing
