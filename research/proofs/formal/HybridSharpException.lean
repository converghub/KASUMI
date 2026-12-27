import HybridSharpGrid

/-! Two limitations. The direct endpoint substitution fails at order zero, and even two equal steps can exceed the largest-step prediction at order two. -/
noncomputable section
namespace Kasumi.HybridSharp
open BuriedFV PressureBox InstrumentReview

variable {x z : ℝ}

theorem zero_missing (hx : 0<x) (hu : x<1) (z : ℝ) :
    rational 0 (InstrumentReview.top 0 z) x < decay x := by
  apply lt_of_lt_of_le _ (rational_bounds 3 hx.le).1
  unfold rational
  apply (div_lt_div_iff_of_pos_right (show 0<1+x by positivity)).mpr
  norm_num [numerator,poly,c,InstrumentReview.top,endpoint,stepDiff]
  linarith only [mul_pos (sub_pos.mpr hu) (pow_pos hx 3)]

theorem affine_again (n : ℕ) (u x : ℝ) :
    rational n u x = rational n 0 x + u*(rational n 1 x-rational n 0 x) := by
  simpa only [sub_zero] using (sub_eq_iff_eq_add'.mp (local_affine n x 0 u))

theorem two_equal (n : ℕ) (u v x : ℝ) :
    excess n u v [x,x] =
      (v-u)*(u+v-1)*(rational n 1 x-rational n 0 x)^2 := by
  simp only [excess,whole,mult_cons]
  rw [affine_again n v x,affine_again n u x]
  simp only [mult,List.map_nil,List.prod_nil]
  ring

theorem second_above (hx : 0<x) (hz : x≤z) (hu : z<1/2) :
    z * |stepDiff 2| * whole 2 [x,x] < cappedGap 2 z [x,x] := by
  have hz₀ := hx.trans_le hz
  have hp : 0 < rational 2 1 x-rational 2 0 x := by
    rw [(rational_width 2 hx.le).1]
    positivity
  have hw := coefficient_width 2 hz₀.le
  have hq : 0 < InstrumentReview.top 2 z - bot 2 z := by
    rw [hw]
    exact mul_pos hz₀ (abs_pos.mpr (difference_ne (by decide)))
  have hf : 0 < bot 2 z + InstrumentReview.top 2 z - 1 := by
    rw [bot,InstrumentReview.top,min_add_max]
    norm_num [endpoint,stepDiff,c]
    linarith only [hu]
  have h := mul_pos (mul_pos hq hf) (pow_pos hp 2)
  rw [←two_equal,excess,hw] at h
  exact sub_pos.mp h

theorem equal_pair_failure (hx : 0<x) (hu : x≤1/28) :
    Small [x,x] ∧ x * |stepDiff 2| * whole 2 [x,x] < cappedGap 2 x [x,x] ∧
    (x+x) * |stepDiff 2| * whole 2 [x,x] < cappedGap 2 (x+x) [x,x] := by
  refine ⟨⟨?_,?_⟩,second_above hx le_rfl (by linarith only [hu]),
    second_above hx (by linarith only [hx]) (by linarith only [hu])⟩
  · simpa using hx.le
  simp only [List.sum_cons,List.sum_nil]
  linarith only [hu]

end Kasumi.HybridSharp
#print axioms Kasumi.HybridSharp.zero_missing
#print axioms Kasumi.HybridSharp.affine_again
#print axioms Kasumi.HybridSharp.two_equal
#print axioms Kasumi.HybridSharp.second_above
#print axioms Kasumi.HybridSharp.equal_pair_failure
