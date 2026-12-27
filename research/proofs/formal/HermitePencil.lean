import HermiteLine

noncomputable section
namespace Kasumi.Buried.Hermite
open Finset
open scoped ComplexConjugate
variable {N : ℕ} (v : ℕ → ℝ) (r c d : ℝ)

theorem real_expansion (N : ℕ) (x y : ℝ) (u : ℕ → ℂ) :
    energy N v x y u =
      ∑ i ∈ range N, ∑ j ∈ range N, (u i*conj (u j)).re*
        (x*moments N v (i+j)+y*moments N v (i+j+1)) := by
  simp [energy,form,Complex.re_sum]

theorem split_complex (N : ℕ) (x y : ℝ) (u : ℕ → ℂ) :
    energy N v x y u =
      energy N v x y (fun i => ↑(u i).re)+energy N v x y (fun i => ↑(u i).im) := by
  simp only [real_expansion,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_neg,sub_neg_eq_add,add_mul,sum_add_distrib,mul_zero,zero_mul,sum_const_zero,
    add_zero]

def Test (N : ℕ) (v : ℕ → ℝ) (x y : ℝ) (u : ℕ → ℝ) :=
  ∑ i ∈ range N, ∑ j ∈ range N, u i*u j*
    (x*moments N v (i+j)+y*moments N v (i+j+1))

theorem real_test (N : ℕ) (x y : ℝ) (u : ℕ → ℝ) :
    energy N v x y (fun i => ↑(u i)) = Test N v x y u := by
  simp [real_expansion,Test]

theorem psd_iff (N : ℕ) (x y : ℝ) : Positive N v x y ↔ ∀ u, 0 ≤ Test N v x y u := by
  constructor
  · intro h u
    rw [←real_test]
    exact h _
  intro h u
  rw [split_complex,real_test,real_test]
  exact add_nonneg (h _) (h _)

theorem pencil (N : ℕ) (x y : ℝ) (u : ℕ → ℝ) :
    Test N (put N v (mix r c d)) x y u =
    mix r (Test N (put N v c) x y u) (Test N (put N v d) x y u) := by
  unfold Test
  rw [←sum_mix]
  refine sum_congr rfl fun i hi => ?_
  rw [←sum_mix]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hi
  have := mem_range.mp hj
  rw [prefix_linear v r c d (i+j) (by omega),prefix_linear v r c d (i+j+1) (by omega)]
  unfold mix
  ring

theorem pencil_endpoints (N : ℕ) (x y : ℝ) (u : ℕ → ℝ) :
    Test N (put N v c) x y u = mix c (Test N (put N v 0) x y u) (Test N (put N v 1) x y u) := by
  simpa [show mix c 0 1=c by unfold mix; ring] using pencil v c 0 1 N x y u

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.real_expansion
#print axioms Kasumi.Buried.Hermite.split_complex
#print axioms Kasumi.Buried.Hermite.real_test
#print axioms Kasumi.Buried.Hermite.psd_iff
#print axioms Kasumi.Buried.Hermite.pencil
#print axioms Kasumi.Buried.Hermite.pencil_endpoints
