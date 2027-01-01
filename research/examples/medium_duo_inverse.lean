import medium_duo_sign

/-! The two-mode inertia admits an explicit inverse. Under a negative shear
load, the center response changes sign at an exact inertia weight, while
the edge response stays strictly negative. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium

def determinant2 (b : Body) (α : ℝ) :=
  (mass0 b + α) * (mass2 b + α) - (mass1 b)^2

theorem det_pos (b : Body) (I : Inertia duoKernel b) : 0 < determinant2 b I.weight := by
  have hp (w : Duo) (hw : w ≠ 0) : 0 < bilinear I w w :=
    lt_of_lt_of_le (mul_pos I.pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw)))
      (positive_form I w)
  have h0 : 0 < mass0 b + I.weight := by
    have hn : vec2 1 0 ≠ 0 := fun h => one_ne_zero (congrArg (fun u : Duo => u 0) h)
    simpa [duo_mass, vec2_zero, vec2_one] using hp _ hn
  have hn : vec2 (-mass1 b) (mass0 b + I.weight) ≠ 0 :=
    fun h => h0.ne' (congrArg (fun u : Duo => u 1) h)
  have h := hp _ hn
  simp only [duo_mass, vec2_zero, vec2_one] at h
  apply pos_of_mul_pos_left _ h0.le
  unfold determinant2
  linarith only [h]

def invert2 (b : Body) (α f g : ℝ) : Duo :=
  vec2 (((mass2 b + α) * f - mass1 b * g) / determinant2 b α)
    (((mass0 b + α) * g - mass1 b * f) / determinant2 b α)

theorem invert2_eq (b : Body) (I : Inertia duoKernel b) (f g : ℝ) :
    solveMass I (vec2 f g) = invert2 b I.weight f g := by
  symm
  apply solve_unique
  intro w
  rw [duo_mass, vec2_work, invert2, vec2_zero, vec2_one]
  field_simp [(det_pos b I).ne']
  unfold determinant2
  ring

theorem initial_center (I : Inertia duoKernel lake) {k : ℝ} (hk : 0 < k) :
    0 < (invert2 lake I.weight 0 (-k)) 0 + (invert2 lake I.weight 0 (-k)) 1 ↔
      I.weight < mass1 lake - mass0 lake := by
  rw [invert2, vec2_zero, vec2_one, ← add_div, lt_div_iff₀ (det_pos lake I), zero_mul]
  conv_rhs => rw [← mul_lt_mul_iff_of_pos_right hk]
  constructor <;> intro h <;> linarith only [h]

theorem initial_edge (I : Inertia duoKernel lake) {k : ℝ} (hk : 0 < k) :
    (invert2 lake I.weight 0 (-k)) 0 + 2 * (invert2 lake I.weight 0 (-k)) 1 < 0 := by
  rw [invert2, vec2_zero, vec2_one, ← mul_div_assoc, ← add_div,
    div_lt_iff₀ (det_pos lake I), zero_mul]
  have hs : mass1 lake < 2 * (mass0 lake + I.weight) := by
    linarith only [interior_ratio.2, I.nonneg]
  linarith only [mul_lt_mul_of_pos_right hs hk]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.det_pos
#print axioms Kasumi.FreeBoundary.Medium.invert2_eq
#print axioms Kasumi.FreeBoundary.Medium.initial_center
#print axioms Kasumi.FreeBoundary.Medium.initial_edge
