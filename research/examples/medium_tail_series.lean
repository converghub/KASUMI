import medium_map
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! A countable family of non-affine displacements. Local majorants
allow differentiation of the Hilbert-valued curve at every real label. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Set Filter
open scoped RealInnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def term (e : ℕ → H) (k n : ℕ) (x : ℝ) : H :=
  (x^(n+k) / ((n+k).factorial : ℝ)) • e n

def expansion (e : ℕ → H) (k : ℕ) (x : ℝ) : H := ∑' n, term e k n x
def series (e : ℕ → H) := expansion e 2
def seriesGrad (e : ℕ → H) := expansion e 1

variable {e : ℕ → H} (he : Orthonormal ℝ e)

theorem majorant (k : ℕ) (R : ℝ) :
    Summable (fun n : ℕ => R^(n+k) / ((n+k).factorial : ℝ)) :=
  (summable_nat_add_iff (f:=fun n : ℕ => R^n / (n.factorial:ℝ)) k).mpr
    (Real.summable_pow_div_factorial R)

theorem term_deriv (e : ℕ → H) (k n : ℕ) (x : ℝ) :
    HasDerivAt (term e (k+1) n) (term e k n x) x := by
  have h : HasDerivAt (fun y : ℝ => y ^ (n+k+1) / ((n+k+1).factorial : ℝ))
      (x^(n+k) / ((n+k).factorial : ℝ)) x := by
    refine (((hasDerivAt_id' x).pow (n+k+1)).div_const _).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, mul_one]
    field_simp
    ring
  exact h.smul_const _

include he

theorem term_le (k n : ℕ) {x R : ℝ} (hx : |x| ≤ R) :
    ‖term e k n x‖ ≤ R^(n+k) / ((n+k).factorial : ℝ) := by
  rw [term, norm_smul, he.norm_eq_one, mul_one, Real.norm_eq_abs, abs_div, abs_pow,
    Nat.abs_cast]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx _) (by positivity)

variable [CompleteSpace H]

theorem term_summable (k : ℕ) (x : ℝ) :
    Summable (fun n => term e k n x) :=
  Summable.of_norm_bounded _ (majorant k |x|) (fun n => term_le he k n le_rfl)

theorem expansion_cont (k : ℕ) : Continuous (expansion e k) := by
  rw [continuous_iff_continuousAt]
  intro x
  let R := |x| + 1
  have hx : x ∈ Ioo (-R) R := abs_lt.mp (lt_add_one _)
  have h : ContinuousOn (expansion e k) (Ioo (-R) R) :=
    continuousOn_tsum (f:=term e k) (fun n => by unfold term; fun_prop)
      (majorant k R) (fun n _ hy => term_le he k n (abs_lt.mpr hy).le)
  exact h.continuousAt (isOpen_Ioo.mem_nhds hx)

theorem expansion_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (expansion e (k+1)) (expansion e k x) x := by
  let R := |x| + 1
  have hx : x ∈ Ioo (-R) R := abs_lt.mp (lt_add_one _)
  exact hasDerivAt_tsum_of_isPreconnected (g:=term e (k+1)) (g':=term e k)
    (majorant k R) isOpen_Ioo isPreconnected_Ioo (fun n y _ => term_deriv e k n y)
    (fun n _ hy => term_le he k n (abs_lt.mpr hy).le) hx (term_summable he (k+1) x) hx

theorem series_deriv (x : ℝ) : HasDerivAt (series e) (seriesGrad e x) x :=
  expansion_deriv he 1 x

theorem series_smooth : ContDiff ℝ 2 (series e) := by
  have h1 : deriv (series e) = seriesGrad e := funext fun x => (series_deriv he x).deriv
  have h0 : deriv (seriesGrad e) = expansion e 0 :=
    funext fun x => (expansion_deriv he 0 x).deriv
  apply (contDiff_succ_iff_deriv (n:=1)).mpr
  refine ⟨fun x => (series_deriv he x).differentiableAt, by simp, ?_⟩
  rw [h1,contDiff_one_iff_deriv,h0]
  exact ⟨fun x => (expansion_deriv he 0 x).differentiableAt, expansion_cont he 0⟩

theorem expansion_coordinate (k n : ℕ) (x : ℝ) :
    ⟪expansion e k x,e n⟫ = x^(n+k)/((n+k).factorial:ℝ) := by
  rw [real_inner_comm,expansion]
  change (innerSL ℝ (e n)) _ = _
  rw [(innerSL ℝ (e n)).map_tsum (term_summable he k x), tsum_eq_single n]
  · change ⟪e n,term e k n x⟫ = _
    rw [term,real_inner_smul_right,real_inner_self_eq_norm_sq,he.norm_eq_one]
    ring
  · intro m hm
    change ⟪e n,term e k m x⟫ = _
    rw [term,real_inner_smul_right,he.inner_eq_zero (Ne.symm hm),mul_zero]

theorem series_coordinate (n : ℕ) (x : ℝ) :
    ⟪series e x,e n⟫ = x^(n+2)/((n+2).factorial:ℝ) :=
  expansion_coordinate he 2 n x

theorem seriesGrad_coordinate (n : ℕ) (x : ℝ) :
    ⟪seriesGrad e x,e n⟫ = x^(n+1)/((n+1).factorial:ℝ) :=
  expansion_coordinate he 1 n x

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.majorant
#print axioms Kasumi.FreeBoundary.Medium.Tail.term_deriv
#print axioms Kasumi.FreeBoundary.Medium.Tail.term_le
#print axioms Kasumi.FreeBoundary.Medium.Tail.term_summable
#print axioms Kasumi.FreeBoundary.Medium.Tail.expansion_cont
#print axioms Kasumi.FreeBoundary.Medium.Tail.expansion_deriv
#print axioms Kasumi.FreeBoundary.Medium.Tail.series_deriv
#print axioms Kasumi.FreeBoundary.Medium.Tail.series_smooth
#print axioms Kasumi.FreeBoundary.Medium.Tail.expansion_coordinate
#print axioms Kasumi.FreeBoundary.Medium.Tail.series_coordinate
#print axioms Kasumi.FreeBoundary.Medium.Tail.seriesGrad_coordinate
