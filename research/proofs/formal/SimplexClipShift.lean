import SimplexBackflowCertificate

/-! A constant RT change by h shifts the normal by (d-1)! h.
After adding h/2, the change in backflow is bounded by |h|/2. The
centering term can be summed exactly from global conservation. -/
noncomputable section
namespace Kasumi.Simplex
open Finset intervalIntegral

variable {d n : ℕ}

def ConstantShift (L : Scalar (Fin d) → ℝ) :=
  ∀ p : Scalar (Fin d), Continuous p → ∀ c : ℝ,
    L (fun x => p x + fact (d-1)*c) = L p + c

theorem shift_edge : ConstantShift edgeIntegral := by
  intro p hp c
  unfold edgeIntegral
  rw [integral_add (f := fun t => p ![t,0]) (g := fun _ => fact (2-1)*c)
    ((line_continuous hp).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),integral_const]
  simp [fact]

theorem triangle_add {p q : Scalar Space} (hp : Continuous p) (hq : Continuous q) :
    triangleIntegral (fun x => p x + q x) = triangleIntegral p + triangleIntegral q := by
  have he (x : ℝ) : ySlice (triangleCut (fun t => p t + q t)) x =
      ySlice (triangleCut p) x + ySlice (triangleCut q) x := by
    have hi {u : Scalar Space} (hu : Continuous u) : Continuous (fun y : ℝ => u ![x,y,0]) :=
      (triangle_continuous hu).comp (continuous_const.prodMk continuous_id)
    exact integral_add ((hi hp).intervalIntegrable _ _) ((hi hq).intervalIntegrable _ _)
  simp only [triangleIntegral,integral2,he]
  exact integral_add ((row_continuous hp).intervalIntegrable _ _)
    ((row_continuous hq).intervalIntegrable _ _)

theorem shift_triangle : ConstantShift triangleIntegral := by
  intro p hp c
  rw [triangle_add hp (q := fun _ => fact (3-1)*c) continuous_const]
  have he := avg_real2 (poly_const 0 (fact 2*c))
  rw [avg_const] at he
  exact congrArg (triangleIntegral p + ·) (mul_left_cancel₀ (fact_nonzero 2) he.symm)

theorem inward_abs (x : ℝ) : 2*max 0 (-x) + x = |x| := by
  rcases le_total 0 x with h|h
  · rw [max_eq_left (neg_nonpos.mpr h),abs_of_nonneg h]
    ring
  · rw [max_eq_right (neg_nonneg.mpr h),abs_of_nonpos h]
    ring

variable {R : Rule (Fin d) n} {f : Side (Fin d)} {L : Scalar (Fin d) → ℝ}
  {p q : Scalar (Fin d)} {h : ℝ}

theorem centered_clip_upper (hL : SideMeasure R f L) (hS : ConstantShift L)
    (hp : Continuous p) (hq : Continuous q)
    (he : ∀ x, OnFace f x → p x - q x = fact (d-1)*h) :
    2*L (negativePart p) + h ≤ 2*L (negativePart q) + |h| := by
  have hi {u : Scalar (Fin d)} (hu : Continuous u) :
      Continuous (fun x => 2 * negativePart u x) :=
    continuous_const.mul (continuous_const.max hu.neg)
  rw [← hL.scale,← hL.scale,← hS _ (hi hp),← hS _ (hi hq)]
  refine hL.mono ((hi hp).add continuous_const) ((hi hq).add continuous_const) ?_
  intro x _ hx
  have ht := abs_sub_abs_le_abs_sub (p x) (q x)
  rw [he x hx,abs_mul,abs_of_pos (fact_pos _),← inward_abs (p x),← inward_abs (q x)] at ht
  unfold negativePart
  linarith [he x hx]

theorem centered_clip (hL : SideMeasure R f L) (hS : ConstantShift L)
    (hp : Continuous p) (hq : Continuous q)
    (he : ∀ x, OnFace f x → p x - q x = fact (d-1)*h) :
    |2*(L (negativePart p) - L (negativePart q)) + h| ≤ |h| := by
  have hu := centered_clip_upper hL hS hp hq he
  have hl := centered_clip_upper hL hS hq hp (h := -h)
    (fun x hx => by rw [mul_neg,← he x hx,neg_sub])
  rw [abs_neg] at hl
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Kasumi.Simplex

#print axioms Kasumi.Simplex.shift_edge
#print axioms Kasumi.Simplex.triangle_add
#print axioms Kasumi.Simplex.shift_triangle
#print axioms Kasumi.Simplex.inward_abs
#print axioms Kasumi.Simplex.centered_clip_upper
#print axioms Kasumi.Simplex.centered_clip
