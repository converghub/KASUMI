import SimplexSegment

/-! Tensor rules for the triangular faces of a tetrahedron. The first
quadrature is normalized with density 2(1-t), the second is uniform.
No argument treats repeated barycentric factors as independent variables. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {n : ℕ} {α β : Type} [Fintype α] [Fintype β]

def trianglePoint (f : Side Space) (t u : ℝ) : Pt Space :=
  match f with
  | none => ![(1-t)*(1-u),t,(1-t)*u]
  | some i => if i = 0 then ![0,t,(1-t)*u] else
    if i = 1 then ![t,0,(1-t)*u] else ![t,(1-t)*u,0]

theorem triangle_on (f : Side Space) (t u : ℝ) : OnFace f (trianglePoint f t u) := by
  cases f with
  | none => simp [OnFace,trianglePoint,slack,Fin.sum_univ_three]; ring
  | some i => fin_cases i <;> simp [OnFace,trianglePoint]

theorem triangle_inside (f : Side Space) {t u : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hu : 0 ≤ u ∧ u ≤ 1) : Inside (trianglePoint f t u) := by
  have ht' := sub_nonneg.mpr ht.2
  have hu' := sub_nonneg.mpr hu.2
  have h₁ := mul_nonneg ht' hu.1
  have h₂ := mul_nonneg ht' hu'
  have h₃ : 0 ≤ 1-(t+(1-t)*u) := by linarith
  constructor
  · intro i
    cases f with
    | none => fin_cases i <;> simp [trianglePoint] <;> first | exact ht.1 | assumption
    | some j =>
      fin_cases j <;> fin_cases i <;> simp [trianglePoint] <;>
        first | exact ht.1 | exact h₁
  · cases f with
    | none =>
      exact le_of_eq (show 0 = slack (trianglePoint none t u) from
        Eq.symm (triangle_on none t u))
    | some j =>
      fin_cases j <;> simp [slack,trianglePoint,Fin.sum_univ_three] <;> linarith

def areaQ (R : Segment α 2 n) (S : Segment β 1 n) (f : Side Space) :
    Scalar Space →ₗ[ℝ] ℝ where
  toFun p := ∑ i, ∑ j, R.w i * S.w j * p (trianglePoint f (R.t i) (S.t j))
  map_add' p q := by simp [mul_add,sum_add_distrib]
  map_smul' c p := by simp [mul_left_comm _ c,mul_sum]

theorem area_powers (R : Segment α 2 n) (S : Segment β 1 n) (a b c : ℕ)
    (ha : a+b+c ≤ n) :
    (∑ i, ∑ j, R.w i * S.w j *
      (R.t i ^ a * ((1-R.t i)*S.t j) ^ b * ((1-R.t i)*(1-S.t j)) ^ c)) =
      fact 2 * fact a * fact b * fact c / fact (2+a+b+c) := by
  rw [← beta_two,← segment_powers (a := a) (b := b+c) R (by decide) (by omega),
    ← segment_powers (a := b) (b := c) S (by decide) (by omega),sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow,mul_pow,pow_add]
  ring

theorem area_total (a : Power Space) : total a = a 0 + a 1 + a 2 := by
  simp only [total,Fin.sum_univ_three,add_assoc]

theorem area_moment (a : Power Space) :
    moment 2 a = fact 2 * fact (a 0) * fact (a 1) * fact (a 2) /
      fact (2+a 0+a 1+a 2) := by
  simp only [moment,numerator,Fin.prod_univ_three,area_total,add_assoc,mul_assoc]

set_option maxHeartbeats 800000 in
theorem area_rule_moments (R : Segment α 2 n) (S : Segment β 1 n) (f : Side Space)
    (a : Power Space) (ha : total a ≤ n) : areaQ R S f (mon a) = faceMoment f a := by
  rw [area_total] at ha
  cases f with
  | none =>
    simpa [areaQ,mon,Fin.prod_univ_three,trianglePoint,faceMoment,area_moment,
      mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm]
      using area_powers R S (a 1) (a 2) (a 0) (by omega)
  | some i =>
    fin_cases i
    · by_cases h : a 0 = 0
      · simpa [areaQ,mon,Fin.prod_univ_three,trianglePoint,faceMoment,area_moment,h,fact_one]
          using area_powers R S (a 1) (a 2) 0 (by omega)
      · simp [areaQ,mon,Fin.prod_univ_three,trianglePoint,faceMoment,h]
    · by_cases h : a 1 = 0
      · simpa [areaQ,mon,Fin.prod_univ_three,trianglePoint,faceMoment,area_moment,h,fact_one]
          using area_powers R S (a 0) (a 2) 0 (by omega)
      · simp [areaQ,mon,Fin.prod_univ_three,trianglePoint,faceMoment,h]
    · by_cases h : a 2 = 0
      · simpa [areaQ,mon,Fin.prod_univ_three,trianglePoint,faceMoment,area_moment,h,fact_one]
          using area_powers R S (a 0) (a 1) 0 (by omega)
      · simp [areaQ,mon,Fin.prod_univ_three,trianglePoint,faceMoment,h]

def areaRule (R : Segment α 2 n) (S : Segment β 1 n) : Rule Space n where
  Q := areaQ R S
  localize f p h := sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
    rw [h _ (triangle_inside f (R.inside i) (S.inside j)) (triangle_on f _ _),mul_zero]
  moments := area_rule_moments R S

end Kasumi.Simplex

#print axioms Kasumi.Simplex.triangle_on
#print axioms Kasumi.Simplex.triangle_inside
#print axioms Kasumi.Simplex.area_powers
#print axioms Kasumi.Simplex.area_total
#print axioms Kasumi.Simplex.area_moment
#print axioms Kasumi.Simplex.area_rule_moments
