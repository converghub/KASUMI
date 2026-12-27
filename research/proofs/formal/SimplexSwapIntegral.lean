import SimplexOutlet
import Mathlib.MeasureTheory.Integral.Prod

/-! Reindexing a triangular face. Fubini on the compact triangle
interchanges its physical chart coordinates. Reversing the interval
on each row swaps the remaining two barycentric coordinates. -/
noncomputable section
namespace Kasumi.Simplex
open intervalIntegral MeasureTheory

def faceTriangle := (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) ∩
  {z : ℝ × ℝ | z.1 + z.2 ≤ 1}

theorem compact_triangle : IsCompact faceTriangle :=
  (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const)

theorem triangle_pair (g : ℝ × ℝ → ℝ) :
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-x), g (x,y)) =
    ∫ x : ℝ, ∫ y : ℝ, faceTriangle.indicator g (x,y) := by
  classical
  rw [integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,← MeasureTheory.integral_indicator measurableSet_Icc]
  congr 1
  funext x
  by_cases h : x ∈ Set.Icc (0:ℝ) 1
  · rw [Set.indicator_of_mem h,integral_of_le (sub_nonneg.mpr h.2),
      ← integral_Icc_eq_integral_Ioc,← MeasureTheory.integral_indicator measurableSet_Icc]
    congr 1
    funext y
    have he : (x,y) ∈ faceTriangle ↔ y ∈ Set.Icc (0:ℝ) (1-x) := by
      simp only [faceTriangle,Set.mem_inter_iff,Set.mem_prod,h,Set.mem_Icc,
        Set.mem_setOf_eq,true_and]
      constructor
      · exact fun h => ⟨h.1.1,by linarith [h.2]⟩
      · exact fun hy => ⟨⟨hy.1,by linarith [h.1,hy.2]⟩,by linarith [hy.2]⟩
    simp only [Set.indicator_apply,he]
  · rw [Set.indicator_of_not_mem h]
    have hy (y : ℝ) : faceTriangle.indicator g (x,y) = 0 :=
      Set.indicator_of_not_mem (fun he => h he.1.1) _
    simp only [hy,integral_zero]

theorem triangle_exchange {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-x), g (x,y)) =
    ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-x), g (y,x) := by
  classical
  have hi : Integrable (faceTriangle.indicator g) (volume.prod volume) :=
    (hg.continuousOn.integrableOn_compact compact_triangle).integrable_indicator compact_triangle.measurableSet
  refine (triangle_pair g).trans (Eq.trans ?_ (triangle_pair (fun z => g z.swap)).symm)
  rw [integral_integral_swap (f := fun x y => faceTriangle.indicator g (x,y)) hi]
  congr 1
  funext x
  congr 1
  funext y
  have he : (y,x) ∈ faceTriangle ↔ (x,y) ∈ faceTriangle := by
    simp only [faceTriangle,Set.mem_inter_iff,Set.mem_prod,Set.mem_setOf_eq]
    rw [and_comm (a := y ∈ Set.Icc (0:ℝ) 1),add_comm y x]
  simp only [Set.indicator_apply,he,Prod.swap_prod_mk]

def swapXY : Labels Space := Equiv.swap (some 0) (some 1)
def swapOY : Labels Space := Equiv.swap none (some 1)

theorem swapXY_point (x y : ℝ) : remap swapXY ![x,y,0] = ![y,x,0] := by
  funext i
  fin_cases i <;> simp [remap,swapXY,Equiv.swap_apply_def,bary,coord,
    show (2:Space) ≠ 1 by decide]

theorem swapOY_point (x y : ℝ) : remap swapOY ![x,y,0] = ![x,1-x-y,0] := by
  funext i
  fin_cases i <;> simp [remap,swapOY,Equiv.swap_apply_def,bary,coord,slack,Fin.sum_univ_three,
    show (2:Space) ≠ 1 by decide]
  ring

theorem triangle_swapXY {q : Scalar Space} (hq : Continuous q) :
    triangleIntegral (q ∘ remap swapXY) = triangleIntegral q := by
  change (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-x), q (remap swapXY ![x,y,0])) = _
  simp only [swapXY_point]
  exact (triangle_exchange (triangle_continuous hq)).symm

theorem triangle_swapOY (q : Scalar Space) :
    triangleIntegral (q ∘ remap swapOY) = triangleIntegral q := by
  change (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-x), q (remap swapOY ![x,y,0])) =
    ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-x), q ![x,y,0]
  congr 1
  funext x
  simp only [swapOY_point]
  rw [integral_comp_sub_left (fun y => q ![x,y,0]) (1-x),sub_self,sub_zero]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.compact_triangle
#print axioms Kasumi.Simplex.triangle_pair
#print axioms Kasumi.Simplex.triangle_exchange
#print axioms Kasumi.Simplex.swapXY_point
#print axioms Kasumi.Simplex.swapOY_point
#print axioms Kasumi.Simplex.triangle_swapXY
#print axioms Kasumi.Simplex.triangle_swapOY
