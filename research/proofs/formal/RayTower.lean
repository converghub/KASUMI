import RayHorner

/-! The matrix is a specification only. One row and the first column are obtained by a single sweep. -/
noncomputable section
namespace Kasumi.Ray
open Cut Finset PressureScan

variable {n m : ℕ} {x y z u w : ℝ} {c r : ℚ} {s s' : Ordering}
variable {A B : Mat ℚ n} {v : Vec ℝ n}
variable {T : Mat ℚ (n+1)} {V : Vec ℝ (n+1)}
variable {p f b : Vec ℚ (n+1)} {d : ℝ}
variable {W : ℕ → ℚ}

def stack (p f : Vec ℚ (n+1)) : (m : ℕ) → Fin (m+1) → Vec ℚ (n+1)
  | 0 => fun _ => f
  | m+1 => Fin.cons (advance p (stack p f m 0)) (stack p f m)

def edge (p f : Vec ℚ (n+1)) :
    (m : ℕ) → Held (Vec ℚ (n+1)) × Vec ℚ (m+1)
  | 0 => (cache f,fun _ => f 0)
  | m+1 =>
    let (q,s) := edge p f m
    let u := cache (advance p q.get)
    (u,Fin.cons (u.get 0) s)

theorem edges (p f : Vec ℚ (n+1)) (m : ℕ) :
    (edge p f m).1.get=stack p f m 0 ∧ (edge p f m).2=fun i => stack p f m i 0 := by
  induction m with
  | zero => simp [edge,stack,cache_eq]
  | succ m ih =>
    simp only [edge,stack,cache_eq,ih.1,ih.2,Fin.cons_zero,true_and]
    funext i
    cases i using Fin.cases <;> simp

theorem floor_row (p f : Vec ℚ (n+1)) (m : ℕ) : stack p f m (Fin.last m)=f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show Fin.last (m+1)=(Fin.last m).succ by rfl,stack,Fin.cons_succ,ih]

theorem link (p f : Vec ℚ (n+1)) {m : ℕ} (i : Fin m) :
    stack p f m i.castSucc=advance p (stack p f m i.succ) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero => rw [Fin.castSucc_zero,stack,Fin.cons_zero,Fin.cons_succ]
    | succ i => rw [←Fin.succ_castSucc,stack,Fin.cons_succ,Fin.cons_succ,ih]

theorem stack_nn (hp : Root p d) (hf : ∀ i, 0≤f i) (m : ℕ) :
    ∀ i j, 0≤stack p f m i j := by
  induction m with
  | zero => exact fun _ => hf
  | succ m ih =>
    intro i j
    cases i using Fin.cases with
    | zero => rw [stack,Fin.cons_zero];exact advance_nn hp.nn (ih _) _
    | succ i => rw [stack,Fin.cons_succ];exact ih _ _

end Kasumi.Ray
#print axioms Kasumi.Ray.edges
#print axioms Kasumi.Ray.floor_row
#print axioms Kasumi.Ray.link
#print axioms Kasumi.Ray.stack_nn
