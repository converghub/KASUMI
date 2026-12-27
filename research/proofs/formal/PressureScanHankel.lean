import PressureScanData

namespace Kasumi.PressureScan
open Cut Finset
open Buried Buried.Hermite

def overrideQ (N : ℕ) (v : ℕ → ℚ) (c : ℚ) (j : ℕ) :=
  if j < N then v j else if j=N then c else 0

def traces (N : ℕ) (v : ℕ → ℚ) : ℕ → Held (ℕ → ℚ)
  | 0 => ⟨(fun _ => N),1⟩
  | n+1 =>
    let u := (traces N v n).get
    let z := -((n:ℚ)+1)*v (n+1)-∑ i ∈ range n, u (n-i)*v (i+1)
    memo (n+2) fun j => if j=n+1 then z else u j

def endpoint (N : ℕ) (v : ℕ → ℚ) (c x y : ℚ) : Held (Cut.Mat ℚ N) :=
  let u := (traces N (overrideQ N v c) (2*N)).get
  tabulate fun i j => x*u (i.val+j.val)+y*u (i.val+j.val+1)

def line (N : ℕ) (v : ℕ → ℚ) (x y : ℚ) : Cut.Line ℚ N :=
  ((endpoint N v 0 x y).get,(endpoint N v 1 x y).get)

def matrices (o : Data) :=
  let v := (coefficients (powersQ o).get o.n).get
  [line o.n v 1 0,line o.n v (o.hi+3) 1,line o.n v (-(o.lo+3)) (-1)]

variable (N : ℕ) (v : ℕ → ℚ) (c x y : ℚ)

theorem override_exact :
    realRow (overrideQ N v c) = put N (realRow v) c := by
  funext j
  simp only [realRow,overrideQ,put]
  split_ifs <;> simp

theorem traces_exact (n j : ℕ) (hj : j ≤ n) :
    ((traces N v n).get j : ℝ) = moments N (realRow v) j := by
  induction n generalizing j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simp [traces,moments]
  | succ n ih =>
    simp only [traces,memo_eq]
    split_ifs with he
    · subst j
      rw [moments]
      push_cast
      congr 1
      exact sum_congr rfl (fun i _ => by rw [ih _ (by omega)]; rfl)
    exact ih _ (by omega)

theorem endpoint_exact :
    mr (endpoint N v c x y).get = block N (put N (realRow v) c) x y := by
  ext i j
  have hh := i.isLt
  have hk := j.isLt
  simp only [mr,endpoint,tabulate_eq,block]
  push_cast
  rw [traces_exact _ _ _ _ (by omega),traces_exact _ _ _ _ (by omega),override_exact]

theorem line_exact :
    lr (line N v x y) = dual N (realRow v) x y := by
  simp only [lr,line,endpoint_exact,Rat.cast_zero,Rat.cast_one,dual]

theorem exact_system (o : Data) {a : Buried.Range} (h : On o a) :
    (matrices o).map lr = system a o.n (computed a o.n o.s (realRow o.raw)) := by
  simp [matrices,show (coefficients (powersQ o).get o.n).get=newtonRow o from rfl,line_exact,row_exact o h,h.1,h.2,system]

end Kasumi.PressureScan
#print axioms Kasumi.PressureScan.override_exact
#print axioms Kasumi.PressureScan.traces_exact
#print axioms Kasumi.PressureScan.endpoint_exact
#print axioms Kasumi.PressureScan.line_exact
#print axioms Kasumi.PressureScan.exact_system
