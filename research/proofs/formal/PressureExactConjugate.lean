import Mathlib.FieldTheory.Separable
import Mathlib.Data.Real.Irrational
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! An irrational real parameter admits a distinct complex specialization with identical rational polynomial identities. This includes transcendental parameters. -/
noncomputable section
namespace Kasumi.PressureExact
open Polynomial
open scoped Polynomial

def comapReal : ℝ →ₐ[ℚ] ℂ :=
  { Complex.ofRealHom with commutes' := fun q => Complex.ofReal_ratCast q }

theorem eval_real (x : ℝ) (p : ℚ[X]) :
    aeval (x:ℂ) p = (aeval x p : ℝ) :=
  aeval_algHom_apply comapReal x p

def Related (x : ℝ) (y : ℂ) :=
  ∀ p : ℚ[X], aeval x p = 0 ↔ aeval y p = 0

theorem other_root {x : ℝ} (hx : Irrational x) (ha : IsIntegral ℚ x) :
    ∃ y : ℂ, y ≠ x ∧ aeval y (minpoly ℚ x) = 0 := by
  let f := (minpoly ℚ x).map (algebraMap ℚ ℂ)
  have hv (z : ℂ) : f.eval z = aeval z (minpoly ℚ x) :=
    eval_map (algebraMap ℚ ℂ) z
  have hd : 2 ≤ f.natDegree := by
    unfold f
    rw [natDegree_map,minpoly.two_le_natDegree_iff ha]
    rintro ⟨q,hq⟩
    exact hx.ne_rat q hq.symm
  have he : f.IsRoot (x:ℂ) := by
    rw [IsRoot.def,hv,eval_real,minpoly.aeval,Complex.ofReal_zero]
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr he
  have hn : q ≠ 0 := by
    intro h
    rw [hq,h,mul_zero,natDegree_zero] at hd
    omega
  have hq' : q.degree ≠ 0 := by
    rw [hq,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C] at hd
    rw [degree_eq_natDegree hn,Ne, Nat.cast_eq_zero]
    omega
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root q hq'
  rw [IsRoot.def] at hz
  refine ⟨z,?_,by rw [←hv,hq,eval_mul,hz,mul_zero]⟩
  rintro rfl
  have hs : (derivative f).eval (x:ℂ) ≠ 0 := by
    unfold f
    rw [derivative_map,eval_map,←aeval_def,eval_real,Ne,Complex.ofReal_eq_zero]
    exact (minpoly.irreducible ha).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ x)
  apply hs
  rw [hq,derivative_mul,eval_add,eval_mul,eval_mul,hz,mul_zero,eval_sub,eval_X,
    eval_C,sub_self,zero_mul,add_zero]

theorem other_value {x : ℝ} (hx : Irrational x) :
    ∃ y : ℂ, y ≠ x ∧ Related x y := by
  by_cases ha : IsIntegral ℚ x
  · obtain ⟨y,hy,hz⟩ := other_root hx ha
    refine ⟨y,hy,fun p => ?_⟩
    rw [←minpoly.dvd_iff,←minpoly.dvd_iff,
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible ha) hz (minpoly.monic ha)]
  have hn : ¬ IsIntegral ℚ (-x) := fun h => ha (by simpa using h.neg)
  refine ⟨((-x:ℝ):ℂ),?_,fun p => ?_⟩
  · intro h
    have he := Complex.ofReal_injective h
    exact hx.ne_zero (by linarith only [he])
  rw [eval_real,Complex.ofReal_eq_zero,←minpoly.dvd_iff,←minpoly.dvd_iff,
    minpoly.eq_zero ha,minpoly.eq_zero hn]

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.eval_real
#print axioms Kasumi.PressureExact.other_root
#print axioms Kasumi.PressureExact.other_value
