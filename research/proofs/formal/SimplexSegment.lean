import SimplexBeta

/-! The one-dimensional edge calculation for a triangle. The missing
barycentric component is inserted at the selected side. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {n : ℕ} {α : Type} [Fintype α]

def linePoint (f : Side Plane) (t : ℝ) : Pt Plane :=
  match f with
  | none => ![1-t,t]
  | some i => if i = 0 then ![0,t] else ![t,0]

theorem line_on (f : Side Plane) (t : ℝ) : OnFace f (linePoint f t) := by
  cases f with
  | none => simp [OnFace,linePoint,slack,Fin.sum_univ_two]
  | some i => fin_cases i <;> simp [OnFace,linePoint]

theorem line_inside (f : Side Plane) {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) :
    Inside (linePoint f t) := by
  constructor
  · intro i
    cases f with
    | none => fin_cases i <;> simp [linePoint] <;> linarith
    | some j => fin_cases j <;> fin_cases i <;> simp [linePoint] <;> linarith
  · cases f with
    | none => simp [slack,linePoint,Fin.sum_univ_two]
    | some j => fin_cases j <;> simp [slack,linePoint,Fin.sum_univ_two] <;> linarith

def lineQ (R : Segment α 1 n) (f : Side Plane) : Scalar Plane →ₗ[ℝ] ℝ where
  toFun p := ∑ i, R.w i * p (linePoint f (R.t i))
  map_add' p q := by simp [mul_add,sum_add_distrib]
  map_smul' c p := by simp [mul_left_comm _ c,mul_sum]

theorem line_total (a : Power Plane) : total a = a 0 + a 1 := Fin.sum_univ_two a

theorem line_moment (a : Power Plane) :
    moment 1 a = betaMoment 1 (a 0) (a 1) := by
  rw [beta_one,moment,numerator,Fin.prod_univ_two,line_total]
  norm_num [Plane,fact,Nat.factorial,add_assoc]

theorem line_rule_moments (R : Segment α 1 n) (f : Side Plane) (a : Power Plane)
    (ha : total a ≤ n) : lineQ R f (mon a) = faceMoment f a := by
  rw [line_total] at ha
  cases f with
  | none =>
    have hq := segment_powers R one_ne_zero (a := a 1) (b := a 0) (by omega)
    rw [beta_one] at hq
    simpa [lineQ,mon,Fin.prod_univ_two,linePoint,faceMoment,line_moment,beta_one,
      mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc] using hq
  | some i =>
    fin_cases i
    · by_cases h : a 0 = 0
      · have hq := R.moments (a 1) (by omega)
        simp only [beta_one,fact_one,mul_one,add_zero] at hq
        simp [faceMoment,line_moment,lineQ,mon,Fin.prod_univ_two,linePoint,h,hq,beta_one,
          fact_one]
      · simp [lineQ,mon,Fin.prod_univ_two,linePoint,h,faceMoment]
    · by_cases h : a 1 = 0
      · have hq := R.moments (a 0) (by omega)
        simp [faceMoment,line_moment,lineQ,mon,Fin.prod_univ_two,linePoint,h,hq]
      · simp [lineQ,mon,Fin.prod_univ_two,linePoint,h,faceMoment]

def edgeRule (R : Segment α 1 n) : Rule Plane n where
  Q := lineQ R
  localize f p h := sum_eq_zero fun i _ => by
    rw [h _ (line_inside f (R.inside i)) (line_on f _),mul_zero]
  moments := line_rule_moments R

end Kasumi.Simplex

#print axioms Kasumi.Simplex.line_on
#print axioms Kasumi.Simplex.line_inside
#print axioms Kasumi.Simplex.line_total
#print axioms Kasumi.Simplex.line_moment
#print axioms Kasumi.Simplex.line_rule_moments
