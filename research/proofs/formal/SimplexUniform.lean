import SimplexControls
import SimplexAdvection

/-! A finite certificate for a spatially uniform divergence tolerance.
The numerator controls need only match the weighted divergence on the
lattice. Compare each control to its own determinant control; no separate
worst-case estimate for numerator and denominator is necessary. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {C H : Word I → ℝ} {x : Pt I} {T : ℝ}

theorem blend_ratio (hx : Inside x) (h : ∀ w, |C w| ≤ T*H w) :
    |blend C x| ≤ T*blend H x := by
  unfold blend
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [abs_mul,abs_of_nonneg (weight_nonneg hx w),mul_left_comm T]
  exact mul_le_mul_of_nonneg_left (h w) (weight_nonneg hx w)

variable {F u U : Field I} {A : Tensor I} {Z : Scalar I}

def Fits (A : Tensor I) (u : Field I) (δ : Side I → ℝ) (c : Coeff I) (C : Word I → ℝ) :=
  ∀ a : Index I (Fintype.card I), blend C (node a) =
    divergence (updated (applyMatrix A u) δ c) (node a)

theorem fits_exists [Nonempty I] (g : Geometry F A Z) (hu : ∀ i, Poly 2 (u i))
    (δ : Side I → ℝ) (c : Coeff I) : ∃ C, SymmetricControls C ∧ Fits A u δ c C := by
  obtain ⟨C,hC,h⟩ := symmetric_expansion (I := I)
    (poly_divergence (poly_updated (poly_pull g hu) δ c))
  exact ⟨C,hC,fun a => congrFun h (node a)⟩

theorem uniform_divergence [Nonempty I] (g : Geometry F A Z) (hu : ∀ i, Poly 2 (u i))
    {δ : Side I → ℝ} {c : Coeff I} (hC : Fits A u δ c C)
    (hH : ∀ y, Z y = blend H y) (h : ∀ w, |C w| ≤ T*H w)
    (hx : Inside x) (hz : 0 < Z x) :
    |geomDiv A Z (transport F Z u δ c) x| ≤ T := by
  have he := sampled_expansion (I := I) (poly_divergence (poly_updated (poly_pull g hu) δ c)) hC
  rw [geomDiv,abs_div,abs_of_pos hz,div_le_iff₀ hz,transport_piola g hz.ne' hu δ c,← he,hH]
  exact blend_ratio hx h

variable {d : ℕ} {σ : ℤ} {s : ℝ} {h : Word (Fin d) → ℤ}

def signedControls (h : Word (Fin d) → ℤ) (s : ℝ) (σ : ℤ) (w : Word (Fin d)) :=
  σ * coefficient h s w

theorem signed_blend (z : ℝ) (y : Pt (Fin d))
    (hz : z = ∑ w, weight w y * coefficient h s w) :
    (σ : ℝ) * z = blend (signedControls h s σ) y := by
  simp only [hz,mul_sum,blend,signedControls,mul_left_comm (weight _ _) (σ : ℝ)]

theorem ordered_test {c : Word (Fin d) → ℝ} (hc : SymmetricControls c)
    (hr : ∀ w, Ordered w → |c w| ≤ T*signedControls h s σ w) (w : Word (Fin d)) :
    |c w| ≤ T*signedControls h s σ w := by
  obtain ⟨v,hv,hord⟩ := ordered_representative w
  have h₁ := hr v hord
  simp only [hc w v hv,signedControls,coefficient,grouped_invariant h hv] at h₁
  exact h₁

end Kasumi.Simplex

#print axioms Kasumi.Simplex.blend_ratio
#print axioms Kasumi.Simplex.fits_exists
#print axioms Kasumi.Simplex.uniform_divergence
#print axioms Kasumi.Simplex.signed_blend
#print axioms Kasumi.Simplex.ordered_test
