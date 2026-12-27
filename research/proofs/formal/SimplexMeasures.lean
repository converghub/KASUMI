import SimplexWeights
import SimplexDensity

/-! With positive element determinants, the quadrature volumes and
the discrete curved areas are strictly positive. Positivity of area
does not require exact integration of a square root. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

open Matrix
open scoped Matrix

variable {a m : ℕ} {F : Field I} {A : Tensor I} {Z : Scalar I} {x : Pt I} {f : Side I}

def PositiveFace (R : Rule I m) :=
  ∀ f p, (∀ x, Inside x → OnFace f x → 0 < p x) → 0 < R.Q f p

def PositiveVolume (V : Volume I a) :=
  ∀ p, (∀ x, Inside x → 0 < p x) → 0 < V.Q p

theorem line_positive : PositiveFace planeRule4 := by
  intro f p h
  unfold planeRule4 edgeRule lineQ
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  exact sum_pos (fun i _ => mul_pos (order4_positive _ _ i)
    (h _ (line_inside f (uniform4.inside i)) (line_on _ _))) univ_nonempty

theorem surface_positive : PositiveFace spaceRule5 := by
  intro f p h
  unfold spaceRule5 areaRule areaQ
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  exact sum_pos (fun i _ => sum_pos (fun j _ =>
    mul_pos (mul_pos (order5_positive _ _ i) (order5_positive _ _ j))
      (h _ (triangle_inside f (collapsed5.inside i) (uniform5.inside j)) (triangle_on _ _ _)))
    univ_nonempty) univ_nonempty

theorem square_inside {r t : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) :
    Inside (![r,(1-r)*t] : Pt Plane) := by
  constructor
  · intro i
    fin_cases i
    · exact hr.1
    · exact mul_nonneg (sub_nonneg.mpr hr.2) ht.1
  · simp [slack,Fin.sum_univ_two]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr ht.2)]

theorem cube_inside {r t u : ℝ}
    (hr : 0 ≤ r ∧ r ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) :
    Inside (![r,(1-r)*t,(1-r)*(1-t)*u] : Pt Space) := by
  have hv := mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr ht.2)
  constructor
  · intro i
    fin_cases i
    · exact hr.1
    · exact mul_nonneg (sub_nonneg.mpr hr.2) ht.1
    · exact mul_nonneg hv hu.1
  · simp [slack,Fin.sum_univ_three]
    nlinarith [mul_nonneg hv (sub_nonneg.mpr hu.2)]

theorem area_positive : PositiveVolume planeVolume4 := by
  intro p h
  unfold planeVolume4 areaVolume areaVolumeQ
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  exact sum_pos (fun i _ => sum_pos (fun j _ =>
    mul_pos (mul_pos (order4_positive _ _ i) (order4_positive _ _ j))
      (h _ (square_inside (collapsed4.inside i) (uniform4.inside j)))) univ_nonempty) univ_nonempty

theorem solid_positive : PositiveVolume spaceVolume4 := by
  intro p h
  unfold spaceVolume4 spaceVolume spaceVolumeQ
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  exact sum_pos (fun i _ => sum_pos (fun j _ => sum_pos (fun k _ =>
    mul_pos (mul_pos (mul_pos (order4_positive _ _ i) (order4_positive _ _ j)) (order4_positive _ _ k))
      (h _ (cube_inside (height4.inside i) (collapsed4.inside j) (uniform4.inside k))))
    univ_nonempty) univ_nonempty) univ_nonempty

def areaVector (A : Tensor I) (f : Side I) (x : Pt I) := conormal f ᵥ* arrayAt A x
def measureFactor (A : Tensor I) (f : Side I) (x : Pt I) :=
  Real.sqrt (∑ i, areaVector A f x i ^ 2)
def discreteArea (R : Rule I m) (A : Tensor I) (f : Side I) :=
  R.Q f (measureFactor A f) / fact (Fintype.card I - 1)

theorem area_pairing (g : Geometry F A Z) (hx : OnFace f x) :
    areaVector A f x ⬝ᵥ point (applyMatrix (jac F) (ray f)) x = Z x := by
  rw [areaVector,← dotProduct_mulVec]
  have he : arrayAt A x *ᵥ point (applyMatrix (jac F) (ray f)) x = Z x • point (ray f) x :=
    funext fun i => apply_jac g (ray f) i x
  rw [he,dotProduct_smul,← normal_dot,normal_ray _ hx,if_pos rfl,smul_eq_mul,mul_one]

theorem measure_positive (g : Geometry F A Z) (hx : OnFace f x) (hz : 0 < Z x) :
    0 < measureFactor A f x := by
  have he := area_pairing g hx
  have h : ∃ i, areaVector A f x i ≠ 0 := by
    by_contra! hn
    simp [dotProduct,hn] at he
    exact hz.ne he
  obtain ⟨i,hi⟩ := h
  exact Real.sqrt_pos.mpr ((sq_pos_of_ne_zero hi).trans_le
    (single_le_sum (f := fun j => areaVector A f x j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)))

theorem measured_area (g : Geometry F A Z) (hz : ∀ x, Inside x → 0 < Z x)
    {R : Rule I m} (hr : PositiveFace R) (f : Side I) : 0 < discreteArea R A f :=
  div_pos (hr f _ (fun _ hy hx => measure_positive g hx (hz _ hy))) (fact_pos _)

omit [DecidableEq I] in
theorem measured_volume (hz : ∀ x, Inside x → 0 < Z x)
    {V : Volume I a} (hv : PositiveVolume V) : 0 < integrate V Z :=
  div_pos (hv Z hz) (fact_pos _)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.line_positive
#print axioms Kasumi.Simplex.surface_positive
#print axioms Kasumi.Simplex.square_inside
#print axioms Kasumi.Simplex.cube_inside
#print axioms Kasumi.Simplex.area_positive
#print axioms Kasumi.Simplex.solid_positive
#print axioms Kasumi.Simplex.area_pairing
#print axioms Kasumi.Simplex.measure_positive
#print axioms Kasumi.Simplex.measured_area
#print axioms Kasumi.Simplex.measured_volume
