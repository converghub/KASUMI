import ImpactOpticsMinimax
import ImpactLensExactDesign

/-! Generating finite devices using rational arithmetic alone. Tests include geometry, invertibility, the pivot of the replacement and all six row norms. -/
noncomputable section
namespace Kasumi.Impact.Port.Optics
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder LensExact
open Design (Grid)

variable {p T h ε R : ℝ} {m n j : ℕ} {x y : Heat}

open Filter
open scoped Topology


def exactPivot (n : ℕ) := pivot (geometry (LensExact.trial n)) (extra (width n))
def exactRows (n : ℕ) := adjusted (geometry (LensExact.trial n)) (extra (width n)) 0

theorem extra_cast (w : ℚ) : embed (extra w) = extra (w:ℝ) := by
  simp only [extra,←cast_coeff]
  push_cast
  rfl

theorem image_cast (u a : Modes ℚ) (i : Fin 5) :
    ((reimage (decodeRows u 0) a i : ℚ):ℝ) = reimage (decodeRows (embed u) 0) (embed a) i := by
  simp only [reimage,basis,Rat.cast_add,Rat.cast_mul,cast_rows,Rat.cast_zero,embed,
    apply_ite Rat.cast,Rat.cast_one]

theorem adjusted_cast (u a : Modes ℚ) :
    castRows (adjusted u a 0) = adjusted (embed u) (embed a) 0 := by
  funext i j
  simp only [castRows,adjusted,changeRow,fixup,Rat.cast_add,Rat.cast_mul,Rat.cast_div,
    Rat.cast_sub,image_cast,cast_rows,Rat.cast_zero,basis,apply_ite Rat.cast,Rat.cast_one]

theorem pivot_cast (n : ℕ) : (exactPivot n:ℝ) = pivot (original n) (addon n) := by
  rw [exactPivot,pivot,image_cast,extra_cast,←param]
  rfl

theorem sequence_cast (n : ℕ) : castRows (exactRows n) = sequence n := by
  rw [exactRows,adjusted_cast,extra_cast,←param]
  rfl

theorem safe_iff (M : Matrix5 ℚ) (R : ℚ) :
    safeRows M R ↔ safeRows (castRows M) (R:ℝ) := by
  refine ⟨transfer,fun h => ⟨fun i => ?_,?_⟩⟩
  · exact Rat.cast_le (K:=ℝ) |>.mp ((cast_size _).symm.le.trans (h.1 i))
  have hc : combination (castRows M) = fun j => ((combination M j : ℚ):ℝ) := by
    funext j
    simp [combination,castRows]
  have ht := h.2
  rw [hc,cast_size] at ht
  exact Rat.cast_le.mp ht

def passes (n : ℕ) (R : ℚ) :=
  legal (LensExact.trial n) ∧ width n ≤ 1/16 ∧ exactPivot n ≠ 0 ∧ safeRows (exactRows n) R

instance (n : ℕ) (R : ℚ) : Decidable (passes n R) := by
  unfold passes safeRows
  infer_instance

theorem pass_iff (n : ℕ) (R : ℚ) :
    passes n R ↔ Fits n ∧ safeRows (sequence n) (R:ℝ) := by
  have hw : width n ≤ 1/16 ↔ (width n:ℝ) ≤ 1/16 := by
    simpa using (Rat.cast_le (K:=ℝ) (p:=width n) (q:=1/16)).symm
  rw [passes,Fits,safe_iff,sequence_cast,hw,←pivot_cast,Rat.cast_ne_zero]
  simp only [and_assoc]

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.extra_cast
#print axioms Kasumi.Impact.Port.Optics.image_cast
#print axioms Kasumi.Impact.Port.Optics.adjusted_cast
#print axioms Kasumi.Impact.Port.Optics.pivot_cast
#print axioms Kasumi.Impact.Port.Optics.sequence_cast
#print axioms Kasumi.Impact.Port.Optics.safe_iff
#print axioms Kasumi.Impact.Port.Optics.pass_iff
