import bath_shock

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


open Filter
open scoped Topology

/-- A translated quartic pulse obeys this same relation for every
displacement. The final weight tests a new point in the interval. -/
def knots (x : ℝ) : Values := ![0.87,0.88,0.89,0.90,0.91,x]
def weights (x : ℝ) : Values :=
  let q := 100*x-87
  ![(q-1)*(q-2)*(q-3)*(q-4)/24,-q*(q-2)*(q-3)*(q-4)/6,
    q*(q-1)*(q-3)*(q-4)/4,-q*(q-1)*(q-2)*(q-4)/6,
    q*(q-1)*(q-2)*(q-3)/24,-1]

def quartic (f : ℝ → ℝ) (x : ℝ) :=
  (weights x 0*f 0.87 + weights x 1*f 0.88) +
  (weights x 2*f 0.89 + weights x 3*f 0.90) + weights x 4*f 0.91

theorem quartic_sum (f : ℝ → ℝ) (x : ℝ) :
    (∑ i, weights x i*f (knots x i)) = quartic f x - f x := by
  rw [six_terms,quartic]
  change _ + _ + (weights x 4 * f 0.91 + (-1)*f x) = _
  rw [← add_assoc,neg_one_mul,← sub_eq_add_neg]
  rfl

theorem quartic_formula (f : ℝ → ℝ) (x : ℝ) :
    let q := 100*x-87
    quartic f x = ((q-1)*(q-2)*(q-3)*(q-4)/24*f 0.87 +
      -q*(q-2)*(q-3)*(q-4)/6*f 0.88) + (q*(q-1)*(q-3)*(q-4)/4*f 0.89 +
      -q*(q-1)*(q-2)*(q-4)/6*f 0.90) + q*(q-1)*(q-2)*(q-3)/24*f 0.91 := rfl

theorem pulse_quartic (x a : ℝ) :
    (∑ i, weights x i*pulse (knots x i + a)) = 0 := by
  rw [quartic_sum (fun y => pulse (y+a)) x]
  rw [quartic_formula]
  unfold pulse
  ring

theorem quartic_smooth (f : ℝ → ℝ) : Differentiable ℝ (quartic f) := by
  simp_rw [show quartic f = (fun x => _) from funext (quartic_formula f)]
  fun_prop

theorem slope_limit {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioo (0.87:ℝ) 0.925)
    (hf : ∀ y ∈ Icc (0.87:ℝ) 0.925, quartic f y = f y)
    (hs : ∀ y z : ℝ, 0.87 ≤ y → z ≤ 0.925 → y ≤ z → (z-y)/32 ≤ f y-f z) :
    HasDerivAt f (deriv f x) x ∧ deriv f x ≤ -1/32 := by
  have hu : ∀ᶠ y in 𝓝 x, y ∈ Ioo (0.87:ℝ) 0.925 := isOpen_Ioo.mem_nhds hx
  have hd : DifferentiableAt ℝ f x := (quartic_smooth f x).congr_of_eventuallyEq
    (hu.mono (fun y hy => (hf y ⟨hy.1.le,hy.2.le⟩).symm))
  refine ⟨hd.hasDerivAt,le_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt) ?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hu] with y h hy
  rw [slope_def_field]
  rcases lt_or_gt_of_ne (show y ≠ x from h) with h'|h'
  · exact (div_le_iff_of_neg (sub_neg.mpr h')).mpr
      (by linarith only [hs y x hy.1.le hx.2.le h'.le])
  · exact (div_le_iff₀ (sub_pos.mpr h')).mpr
      (by linarith only [hs x y hx.1.le hy.2.le h'.le])

end Kasumi.Bath
end
#print axioms Kasumi.Bath.quartic_sum
#print axioms Kasumi.Bath.quartic_formula
#print axioms Kasumi.Bath.pulse_quartic
#print axioms Kasumi.Bath.quartic_smooth
#print axioms Kasumi.Bath.slope_limit
