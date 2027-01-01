import release_bounds
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Characteristic speeds for a right-moving solid front. Ahead is the
right trace. Strict mechanical dissipation alone does not enforce the
two strict characteristic speed inequalities. -/
noncomputable section
namespace Kasumi.Release
open Set

def sound (j : ℝ) := Real.sqrt ((2/j^3+4*(3*j^2-1))/2)

theorem characteristic {j : ℝ} (hj : 0.6 ≤ j) : HasDerivAt P (-2*(sound j)^2) j := by
  have hp : 0 < j := by linarith
  have hn : 0 ≤ 3*j^2-1 := by nlinarith
  have h := hasDerivAt_id' j
  have h₂ := h.pow 2
  apply (((hasDerivAt_const j (1:ℝ)).div h₂ (by dsimp; positivity)).add
    ((h.const_mul 4).mul (h₂.const_sub 1))).congr_deriv
  unfold sound
  rw [Real.sq_sqrt (by positivity)]
  norm_num
  field_simp
  ring

theorem sound_start : sound x < 2 := by
  apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)).mpr
  norm_num [x]

theorem sound_floor {j a b : ℝ} (hj : j ∈ Icc a b) (ha : 0 < a)
    (hc : 2.1^2 ≤ (2/b^3+4*(3*a^2-1))/2) : 2.1 ≤ sound j := by
  obtain ⟨hl,hr⟩ := hj
  have hjp := ha.trans_le hl
  apply Real.le_sqrt_of_sq_le (hc.trans ?_)
  gcongr

theorem direct_lax {z : ℝ} (hz : z ∈ Icc 0.978 0.982) :
    sound x < S x z ∧ S x z < sound z := by
  have h := direct_speed hz
  have k := sound_floor hz (by norm_num) (by norm_num)
  exact ⟨sound_start.trans_le h.1,by linarith only [h.2,k]⟩

theorem split_fails {y z : ℝ} (hy : y ∈ Icc 0.6 0.601) (hz : z ∈ Icc 0.978 0.982) :
    S y z < sound y := by
  have k := sound_floor hy (by norm_num) (by norm_num)
  linarith only [(split_speed hy hz).2.2,k]

theorem leading_lax {y : ℝ} (hy : y ∈ Icc 0.6 0.601) :
    sound x < S x y ∧ S x y < sound y := by
  have h := (split_speed hy (z := 0.978) ⟨le_rfl,by norm_num⟩).1
  have k := sound_floor hy (by norm_num) (by norm_num)
  constructor <;> linarith only [h.1,h.2,sound_start,k]

end Kasumi.Release
end
#print axioms Kasumi.Release.characteristic
#print axioms Kasumi.Release.sound_start
#print axioms Kasumi.Release.sound_floor
#print axioms Kasumi.Release.direct_lax
#print axioms Kasumi.Release.split_fails
#print axioms Kasumi.Release.leading_lax
