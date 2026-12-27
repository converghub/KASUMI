import CutPivot

noncomputable section
namespace Kasumi.Cut
open Finset
variable {n : ℕ}

def vr (u : Vec ℚ n) : Vec ℝ n := fun i => u i
def mr (M : Mat ℚ n) : Mat ℝ n := fun i j => M i j

variable (M : Mat ℚ (n+1)) (v : Vec ℚ n)

theorem q_real (A : Mat ℚ n) : q (mr A) (vr v) = ↑(q A v) := by
  simp [q,mr,vr]

theorem pair_real (w : Vec ℚ n) : pair (vr w) (vr v) = ↑(pair w v) := by
  simp [pair,vr]

theorem join_real (x : ℚ) : join (x:ℝ) (vr v) = vr (join x v) := by
  funext i
  cases i using Fin.cases <;> simp [join,vr]

theorem row_real : row (mr M) = vr (row M) := by
  ext i
  simp [row,mr,vr]

theorem tail_real : tail (mr M) = mr (tail M) := rfl

theorem pivot_real : entry (mr M) = ↑(entry M) := rfl

theorem zero_real (n : ℕ) : vr (0 : Vec ℚ n) = 0 := by ext; simp [vr]

theorem one_real (n : ℕ) : join 1 (0 : Vec ℝ n) = vr (join 1 (0 : Vec ℚ n)) := by
  simpa [zero_real] using join_real (0 : Vec ℚ n) 1

theorem schur_real : schur (mr M) = mr (schur M) := by
  ext i j
  simp [schur,tail_real,row_real,pivot_real,mr,vr]

theorem flare_real : flare (mr M) = vr (flare M) := by
  rw [flare,flare,tail_real,row_real,q_real,pair_real,←join_real]
  push_cast
  rfl

theorem lift_real : lift (mr M) (vr v) = vr (lift M v) := by
  rw [lift,lift,row_real,pair_real,pivot_real,←join_real]
  push_cast
  rfl

end Kasumi.Cut
#print axioms Kasumi.Cut.q_real
#print axioms Kasumi.Cut.pair_real
#print axioms Kasumi.Cut.join_real
#print axioms Kasumi.Cut.row_real
#print axioms Kasumi.Cut.tail_real
#print axioms Kasumi.Cut.pivot_real
#print axioms Kasumi.Cut.zero_real
#print axioms Kasumi.Cut.one_real
#print axioms Kasumi.Cut.schur_real
#print axioms Kasumi.Cut.flare_real
#print axioms Kasumi.Cut.lift_real
