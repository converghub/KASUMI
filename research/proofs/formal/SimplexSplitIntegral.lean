import SimplexKnotMove
import SimplexSwapIntegral

/-! Exact integral splitting along each edge of a reference face.
The parameters t and 1-t identify the same cut point. Both children
are required, irrespective of the reason the cut was selected. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

open intervalIntegral

def DividesFace (L : Scalar I → ℝ) (i j : Side I) :=
  ∀ q, Continuous q → ∀ t : ℝ, 0 < t → t < 1 →
    L q = (1-t) * L (q ∘ moveKnot i j t) + t * L (q ∘ moveKnot j i (1-t))

theorem reverse_division {L : Scalar I → ℝ} {i j : Side I} (h : DividesFace L i j) :
    DividesFace L j i := by
  intro q hq t ht ht'
  have he := h q hq (1-t) (sub_pos.mpr ht') (sub_lt_self _ ht)
  rw [sub_sub_cancel,add_comm] at he
  exact he

theorem relabel_division {L : Scalar I → ℝ} {i j : Side I} (h : DividesFace L i j)
    (e : Labels I) (hl : ∀ q, Continuous q → L (q ∘ remap e) = L q) :
    DividesFace L (e i) (e j) := by
  intro q hq t ht ht'
  have he := h (q ∘ remap e) (hq.comp (remap_cont e)) t ht ht'
  have hu (r s : Side I) (a : ℝ) :
      (q ∘ remap e) ∘ moveKnot r s a = (q ∘ moveKnot (e r) (e s) a) ∘ remap e :=
    funext fun x => congrArg q (remap_move e r s a x)
  rw [hl q hq,hu,hu,hl _ (hq.comp (move_cont _ _ _)),hl _ (hq.comp (move_cont _ _ _))] at he
  exact he

theorem split_segment {g : ℝ → ℝ} (hg : Continuous g) (r : ℝ) {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) :
    (∫ y in (0:ℝ)..r, g y) =
      (1-t) * (∫ y in (0:ℝ)..r, g ((1-t)*y)) +
      t * (∫ y in (0:ℝ)..r, g (t*y+(1-t)*r)) := by
  have hs := (sub_pos.mpr ht').ne'
  rw [integral_comp_mul_left g hs,integral_comp_mul_add g ht.ne',
    smul_eq_mul,smul_eq_mul,mul_inv_cancel_left₀ hs,mul_inv_cancel_left₀ ht.ne',
    mul_zero,mul_zero,zero_add,show t*r+(1-t)*r = r by ring]
  exact (integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)).symm

theorem line_left (x t : ℝ) :
    moveKnot (some 0) none t ![x,0] = ![(1-t)*x,0] := by
  funext i
  fin_cases i <;> simp [moveKnot,knot,bary,coord]
  ring

theorem line_right (x t : ℝ) :
    moveKnot none (some 0) (1-t) ![x,0] = ![t*x+(1-t)*1,0] := by
  funext i
  fin_cases i <;> simp [moveKnot,knot,bary,coord,slack,Fin.sum_univ_two]
  ring

theorem divide_line : DividesFace edgeIntegral (some 0) none := by
  intro q hq t ht ht'
  simp only [edgeIntegral,Function.comp_apply,line_left,line_right]
  exact split_segment (line_continuous hq) 1 ht ht'

theorem area_left (x y t : ℝ) :
    moveKnot (some 1) none t ![x,y,0] = ![x,(1-t)*y,0] := by
  funext i
  fin_cases i <;> simp [moveKnot,knot,bary,coord,show (2:Space) ≠ 1 by decide]
  ring

theorem area_right (x y t : ℝ) :
    moveKnot none (some 1) (1-t) ![x,y,0] = ![x,t*y+(1-t)*(1-x),0] := by
  funext i
  fin_cases i <;> simp [moveKnot,knot,bary,coord,slack,Fin.sum_univ_three,
    show (2:Space) ≠ 1 by decide]
  ring

theorem divide_area : DividesFace triangleIntegral (some 1) none := by
  intro q hq t ht ht'
  have hl := row_continuous (hq.comp (move_cont (some 1) none t))
  have hr := row_continuous (hq.comp (move_cont none (some 1) (1-t)))
  unfold triangleIntegral integral2
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((continuous_const.mul hl).intervalIntegrable _ _)
    ((continuous_const.mul hr).intervalIntegrable _ _)]
  congr 1
  funext x
  change (∫ y in (0:ℝ)..(1-x), q ![x,y,0]) =
    (1-t)*(∫ y in (0:ℝ)..(1-x), q (moveKnot (some 1) none t ![x,y,0])) +
    t*(∫ y in (0:ℝ)..(1-x), q (moveKnot none (some 1) (1-t) ![x,y,0]))
  simp only [area_left,area_right]
  exact split_segment (g := fun y => q ![x,y,0])
    ((triangle_continuous hq).comp (continuous_const.prodMk continuous_id)) (1-x) ht ht'

theorem edge_divides {i j : Side Plane} (hi : i ≠ some 1) (hj : j ≠ some 1)
    (hne : i ≠ j) : DividesFace edgeIntegral i j := by
  have ha (f : Side Plane) (hf : f ≠ some 1) : f = none ∨ f = some 0 := by
    cases f with
    | none => exact Or.inl rfl
    | some a => fin_cases a <;> simp_all
  rcases ha i hi with rfl|rfl <;> rcases ha j hj with rfl|rfl <;>
    first | exact (hne rfl).elim | exact divide_line | exact reverse_division divide_line

theorem triangle_divides {i j : Side Space} (hi : i ≠ some 2) (hj : j ≠ some 2)
    (hne : i ≠ j) : DividesFace triangleIntegral i j := by
  have ha (f : Side Space) (hf : f ≠ some 2) : f = none ∨ f = some 0 ∨ f = some 1 := by
    cases f with
    | none => exact Or.inl rfl
    | some a => fin_cases a <;> simp_all
  have hx : DividesFace triangleIntegral (some 0) none := by
    simpa [swapXY] using relabel_division divide_area swapXY (fun _ hg => triangle_swapXY hg)
  have hy : DividesFace triangleIntegral (some 0) (some 1) := by
    simpa [swapOY,Equiv.swap_apply_def] using relabel_division hx swapOY (fun g _ => triangle_swapOY g)
  rcases ha i hi with rfl|rfl|rfl <;> rcases ha j hj with rfl|rfl|rfl <;>
    first | exact (hne rfl).elim | exact divide_area | exact reverse_division divide_area
          | exact hx | exact reverse_division hx | exact hy | exact reverse_division hy

end Kasumi.Simplex

#print axioms Kasumi.Simplex.reverse_division
#print axioms Kasumi.Simplex.relabel_division
#print axioms Kasumi.Simplex.split_segment
#print axioms Kasumi.Simplex.line_left
#print axioms Kasumi.Simplex.line_right
#print axioms Kasumi.Simplex.divide_line
#print axioms Kasumi.Simplex.area_left
#print axioms Kasumi.Simplex.area_right
#print axioms Kasumi.Simplex.divide_area
#print axioms Kasumi.Simplex.edge_divides
#print axioms Kasumi.Simplex.triangle_divides
