import CutEnclose
import HermiteExact

noncomputable section
namespace Kasumi.Buried.Hermite
open scoped ComplexConjugate
open Cut
open Set
variable {a : Range} {N : ℕ} {s ε : ℝ} {R : ℕ → ℝ} {v : ℕ → ℝ}
  {x y c d r : ℝ}

def block (N : ℕ) (v : ℕ → ℝ) (x y : ℝ) : Mat ℝ N := fun i j =>
  x*moments N v (i.val+j.val)+y*moments N v (i.val+j.val+1)

def dual (N : ℕ) (v : ℕ → ℝ) (x y : ℝ) : Line ℝ N :=
  (block N (put N v 0) x y, block N (put N v 1) x y)

def system (a : Range) (N : ℕ) (v : ℕ → ℝ) : List (Line ℝ N) :=
  [dual N v 1 0, dual N v (a.hi+3) 1, dual N v (-(a.lo+3)) (-1)]

def start (a : Range) (N : ℕ) (s ε : ℝ) (R : ℕ → ℝ) : Box ℝ :=
  (left a N s ε R,right a N s ε R)

theorem on_block (N : ℕ) (v : ℕ → ℝ) (x y : ℝ) (w : ℕ → ℝ) :
    q (block N v x y) (fun i => w i.val) = Test N v x y w := by
  unfold Test
  rw [←Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Fin.sum_univ_eq_sum_range]
  rfl

theorem on_line (N : ℕ) (v : ℕ → ℝ) (x y c : ℝ) (w : ℕ → ℝ) :
    q (atValue (dual N v x y) c) (fun i => w i.val) = Test N (put N v c) x y w := by
  rw [affine,dual,pencil_endpoints v c N x y w]
  simp only [on_block,mix]

theorem allowed_iff :
    Cut.allowed (dual N v x y) c ↔ Positive N (put N v c) x y := by
  rw [psd_iff]
  constructor
  · intro h w
    rw [←on_line]
    exact h _
  intro h u
  let w : ℕ → ℝ := fun i => if hi : i < N then u ⟨i,hi⟩ else 0
  have ht : (fun i : Fin N => w i.val) = u := by ext i; simp [w]
  rw [←ht,on_line]
  exact h w

theorem system_iff :
    Kind (system a N v) c ↔ Feasible a N (put N v c) := by
  simp only [Kind,system,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    forall_const,true_and,and_true,allowed_iff]
  exact ⟨fun ⟨p,q,r⟩ => ⟨p,q,r⟩,fun hf => ⟨hf.real,hf.low,hf.high⟩⟩

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.on_block
#print axioms Kasumi.Buried.Hermite.on_line
#print axioms Kasumi.Buried.Hermite.allowed_iff
#print axioms Kasumi.Buried.Hermite.system_iff
