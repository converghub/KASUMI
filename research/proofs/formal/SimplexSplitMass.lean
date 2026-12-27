import SimplexBinomial

/-! The inward masses of two child nets add to the parent mass times
the extra integer denominator. The statement uses no approximation of
the zero set and holds for every strictly interior cut. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {d p n : ℕ} {R : Rule (Fin d) n} {f : Side (Fin d)}
  {L : Scalar (Fin d) → ℝ}

def rowMeasure (f : Side (Fin d)) (p : ℕ) :=
  ((faceRows f p).card : ℝ) * fact (d-1)

def reverseMass (L : Scalar (Fin d) → ℝ) (f : Side (Fin d)) (h : Row d p → ℤ) :=
  rowMeasure f p * L (negativePart (traceBlend h))

theorem clipped_rescale (hL : SideMeasure R f L) {s : ℝ} (hs : 0 ≤ s)
    {q g : Scalar (Fin d)} (he : ∀ x, OnFace f x → q x = s*g x) :
    L (negativePart q) = s*L (negativePart g) := by
  rw [← hL.scale]
  exact hL.same _ _ fun x hx => by
    simp only [negativePart,he x hx,mul_max_of_nonneg _ _ hs,mul_zero,mul_neg]

theorem child_mass (hL : SideMeasure R f L) (h : Row d p → ℤ)
    (i j : Side (Fin d)) {r u : ℤ} (hr : 0 < r) (hu : 0 < u) :
    reverseMass L f (childNet i j r u h) =
      (splitDen p r u : ℝ)*(1-part r u)*rowMeasure f p*
      L (negativePart (traceBlend h) ∘ moveKnot i j (part r u)) := by
  have hs := mul_pos (splitDen_positive p hr hu) (sub_pos.mpr (part_inside hr hu).2)
  have hi := clipped_rescale hL hs.le (g := traceBlend h ∘ moveKnot i j (part r u))
    (fun x _ => child_identity i j hr hu h x)
  rw [reverseMass,hi]
  rw [show negativePart (traceBlend h ∘ moveKnot i j (part r u)) =
      negativePart (traceBlend h) ∘ moveKnot i j (part r u) from rfl]
  ring

theorem split_mass (hL : SideMeasure R f L) {i j : Side (Fin d)}
    (hc : DividesFace L i j) {r u : ℤ} (hr : 0 < r) (hu : 0 < u) (h : Row d p → ℤ) :
    reverseMass L f h =
      (reverseMass L f (childNet i j r u h) + reverseMass L f (childNet j i u r h)) /
        (splitDen p r u : ℝ) := by
  have hg : Continuous (negativePart (traceBlend h)) :=
    continuous_const.max (poly_contDiff (trace_polynomial h)).continuous.neg
  have ht := hc _ hg _ (part_inside hr hu).1 (part_inside hr hu).2
  rw [part_complement hr hu] at ht
  apply (eq_div_iff (splitDen_positive p hr hu).ne').mpr
  rw [child_mass hL h i j hr hu,child_mass hL h j i hu hr,
    show splitDen p u r = splitDen p r u by rw [splitDen,splitDen,add_comm],
    part_complement hr hu,part_complement hu hr,reverseMass,ht]
  ring

def boostNet (k : ℤ) (h : Row d p → ℤ) (w : Row d p) := k * h w

theorem boost_symmetric (k : ℤ) {h : Row d p → ℤ} (hh : RowSymmetric h) :
    RowSymmetric (boostNet k h) :=
  fun _ _ hv => congrArg (k * ·) (hh _ _ hv)

theorem boost_mass (hL : SideMeasure R f L) (h : Row d p → ℤ) {k : ℤ} (hk : 0 < k) :
    reverseMass L f h = reverseMass L f (boostNet k h) / (k:ℝ) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  apply (eq_div_iff hp.ne').mpr
  have he (x : Pt (Fin d)) : traceBlend (boostNet k h) x = k * traceBlend h x := by
    simp only [traceBlend,boostNet,Int.cast_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [reverseMass,reverseMass,clipped_rescale hL hp.le (fun x _ => he x)]
  ring

theorem mass_conversion (hL : SideMeasure R f L) {h : Row d p → ℤ}
    {s : ℝ} (hs : 0 < s) (q : Scalar (Fin d)) (he : ∀ x, OnFace f x → traceBlend h x = s*q x) :
    reverseMass L f h = rowMeasure f p * s * L (negativePart q) := by
  rw [reverseMass,clipped_rescale hL hs.le he,mul_assoc]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.clipped_rescale
#print axioms Kasumi.Simplex.child_mass
#print axioms Kasumi.Simplex.split_mass
#print axioms Kasumi.Simplex.boost_symmetric
#print axioms Kasumi.Simplex.boost_mass
#print axioms Kasumi.Simplex.mass_conversion
