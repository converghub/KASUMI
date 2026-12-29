import ImpactCylinderRimExtremal

/-! Coordinate-free extraction for every orientation of the optimal
simplex. Only the baseline frame needs to be identified. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

variable {U : Quad} {a : ℝ}

def weighted (U : Quad) (f : Four → ℝ) : Vec := ∑ i, f i • U i
def tail (s : Samples) (i : Four) := s i.succ
def reorder (j : Fin 5) (s : Samples) : Samples := Fin.cons (s j) (s ∘ j.succAbove)

def extract (U : Quad) (a : ℝ) (s : Samples) : Rows :=
  (s 0,(4*a^2)⁻¹ • weighted U (tail s), ((∑ i, tail s i) - 4*s 0)/(6*a^2))

theorem project_weighted (u : Vec) (U : Quad) (f : Four → ℝ) :
    dot u (weighted U f) = ∑ i, f i * dot u (U i) := by
  simp only [dot,weighted,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    mul_left_comm (u _) (f _)]
  rw [Finset.sum_comm]

theorem project_simplex (h : Simplex U a) (f : Four → ℝ) (k : Four) :
    dot (U k) (weighted U f) = 4*a^2*f k - a^2*(∑ i, f i) := by
  rw [project_weighted]
  calc
    _ = ∑ i, ((if i = k then 4*a^2*f k else 0) - a^2 * f i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [h]
      by_cases he : i = k
      · subst i; simp; ring
      simp [he,Ne.symm he]
      ring
    _ = _ := by rw [Finset.sum_sub_distrib,← Finset.mul_sum]; simp

theorem weighted_square (h : Simplex U a) (f : Four → ℝ) :
    sqv (weighted U f) = 4*a^2*(∑ i, (f i)^2) - a^2*(∑ i, f i)^2 := by
  rw [sqv,project_weighted]
  have he (i : Four) :
      f i * dot (weighted U f) (U i) = 4*a^2*(f i)^2 - (a^2*(∑ j, f j))*f i := by
    have hs : dot (weighted U f) (U i) = dot (U i) (weighted U f) := by
      simp [dot,mul_comm]
    rw [hs,project_simplex h]
    ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem extract_samples (ha : 0 < a) (h : Simplex U a) (s : Samples) :
    measurements (centered U) (extract U a s) = s := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · exact evaluated_origin _
  change evaluate (extract U a s) (U k) = tail s k
  have he : dot (U k) ((4*a^2)⁻¹ • weighted U (tail s)) =
      (4*a^2)⁻¹ * dot (U k) (weighted U (tail s)) := by
    simp only [dot,Pi.smul_apply,smul_eq_mul,mul_left_comm (U k _) ((4*a^2)⁻¹),← Finset.mul_sum]
  simp only [evaluate,extract,he,project_simplex h,h k k,if_true]
  field_simp
  ring

theorem extract_injective (ha : 0 < a) (h : Simplex U a) :
    Function.Injective (measurements (centered U)) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mpr
  · exact fun s => ⟨_,extract_samples ha h s⟩
  simp [Rows,Vec,Axis,Module.finrank_prod]

theorem reordered_rows {V : Fin 5 → Vec} (x : Rows) (j : Fin 5) (hj : V j = 0) :
    reorder j (measurements V x) = measurements (centered (V ∘ j.succAbove)) x := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · exact congrArg (evaluate x) hj
  rfl

theorem extract_difference (ha : 0 < a) (h : Simplex U a) (s : Samples) (x : Rows) :
    extract U a s - x = extract U a (s - measurements (centered U) x) := by
  apply extract_injective ha h
  rw [map_sub,extract_samples ha h,extract_samples ha h]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.project_weighted
#print axioms Kasumi.Impact.Atlas.Cylinder.project_simplex
#print axioms Kasumi.Impact.Atlas.Cylinder.weighted_square
#print axioms Kasumi.Impact.Atlas.Cylinder.extract_samples
#print axioms Kasumi.Impact.Atlas.Cylinder.extract_injective
#print axioms Kasumi.Impact.Atlas.Cylinder.reordered_rows
#print axioms Kasumi.Impact.Atlas.Cylinder.extract_difference
