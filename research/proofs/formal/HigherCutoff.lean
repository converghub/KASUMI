import HigherFormula

/-! Exact saturation threshold, including a perfect reading and any redundant degree below N. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

def depth (N k : ℕ) (e : ℝ) := (2*e/(coefficient N k:ℝ)) ^ ((k:ℝ)⁻¹)
def endpoint (a : Range) (N k : ℕ) (e : ℝ) :=
  if k<N then a.hi else min a.hi (a.lo+4*depth N k e)

variable {e : ℝ}
theorem depth_nonneg (N k : ℕ) (he : 0≤e) : 0≤depth N k e := by
  unfold depth
  exact Real.rpow_nonneg (by positivity) _

theorem contact (hn : 0<N) (hk : N≤k) (he : 0≤e) :
    coefficient N k * depth N k e^k = 2*e := by
  have hc : (0:ℝ)<coefficient N k := by exact_mod_cast positive_coefficient hn hk
  rw [depth,Real.rpow_inv_natCast_pow (by positivity) (by omega : k≠0),
    mul_div_cancel₀ _ hc.ne']

theorem contained (a : Range) (N k : ℕ) (he : 0≤e) : Admits a (endpoint a N k e) := by
  unfold endpoint
  split
  · exact right a
  exact ⟨le_min a.valid (le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (depth_nonneg N k he))),min_le_left ..⟩

theorem cutoff (hn : 0<N) (hv : Admits a v) (he : 0≤e) :
    arc a N (power N k a.lo) v≤2*e ↔ v≤endpoint a N k e := by
  rw [formula hn _ hv,endpoint]
  split
  · rename_i hk
    rw [vanishes hk,Nat.cast_zero,zero_mul]
    exact iff_of_true (by positivity) hv.2
  rename_i hk
  have hf := Nat.le_of_not_gt hk
  have hc : (0:ℝ)<coefficient N k := by exact_mod_cast positive_coefficient hn hf
  rw [←contact hn hf he,mul_le_mul_iff_of_pos_left hc,
    pow_le_pow_iff_left₀ (by linarith only [hv.1]) (depth_nonneg N k he) (by omega),
    le_min_iff,and_iff_right hv.2]
  constructor <;> intro h <;> linarith

theorem sensor_limit (a : Range) (hn : 2≤N) (he : 0≤e) (k : ℕ) :
    limit a N (power N k a.lo) e = endpoint a N k e := by
  have hp := (sensor N k (le_refl a.lo)).toResponse
  have hs := (maximum hp hn he).1
  exact le_antisymm ((cutoff (by omega : 0<N) hs.1 he).mp hs.2)
    ((below hp hn he (contained a N k he)).mp ((cutoff (by omega : 0<N)
      (contained a N k he) he).mpr le_rfl))

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.depth_nonneg
#print axioms Kasumi.Buried.Moment.Higher.contact
#print axioms Kasumi.Buried.Moment.Higher.contained
#print axioms Kasumi.Buried.Moment.Higher.cutoff
#print axioms Kasumi.Buried.Moment.Higher.sensor_limit
