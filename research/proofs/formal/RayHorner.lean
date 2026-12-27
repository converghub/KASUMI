import RayAdvance

/-! k applications of the sparse companion, each held once. Nonnegative coefficients are never subtracted during evaluation. -/
noncomputable section
namespace Kasumi.Ray
open Cut Finset PressureScan

variable {n m : ℕ} {x y z u w : ℝ} {c r : ℚ} {s s' : Ordering}
variable {A B : Mat ℚ n} {v : Vec ℝ n}
variable {T : Mat ℚ (n+1)} {V : Vec ℝ (n+1)}
variable {p f b : Vec ℚ (n+1)} {d : ℝ}
variable {W : ℕ → ℚ}

def put (f : Vec ℚ (n+1)) (c : ℚ) : Vec ℚ (n+1) :=
  fun j => f j + if j=Fin.last n then c else 0

def fold (p : Vec ℚ (n+1)) (W : ℕ → ℚ) : ℕ → ℕ → Held (Vec ℚ (n+1))
  | 0,_ => cache (fun _ => 0)
  | k+1,j => cache (put (advance p (fold p W k (j+1)).get) (W j))

def polynomialAt (W : ℕ → ℚ) (k j : ℕ) (d : ℝ) :=
  ∑ i∈Finset.range k, (W (i+j):ℝ)*d^i

theorem put_score (f : Vec ℚ (n+1)) (c : ℚ) (d : ℝ) :
    score (put f c) d=score f d+(c:ℝ)*powerVec (n+1) d (Fin.last n) := by
  unfold score put
  simp only [Rat.cast_add,add_mul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)];simp
  intro j _ h; simp [h]

theorem shift_series (W : ℕ → ℚ) (k j : ℕ) (d : ℝ) :
    polynomialAt W (k+1) j d=d*polynomialAt W k (j+1) d+W j := by
  rw [polynomialAt,Finset.sum_range_succ',polynomialAt,Finset.mul_sum,
    Nat.zero_add,pow_zero,mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show i+1+j=i+(j+1) by omega]
  ring

theorem fold_exact (hp : Root p d) (W : ℕ → ℚ) (k j : ℕ) :
    score (fold p W k j).get d=polynomialAt W k j d*powerVec (n+1) d (Fin.last n) := by
  induction k generalizing j with
  | zero => simp [fold,score,cache_eq,polynomialAt]
  | succ k ih =>
    rw [fold,cache_eq,put_score,advance_score hp,ih,shift_series]
    ring

theorem fold_nn (hp : Root p d) (hW : ∀ j, 0≤W j) (k j : ℕ) :
    ∀ i, 0≤(fold p W k j).get i := by
  induction k generalizing j with
  | zero => simp [fold,cache_eq]
  | succ k ih =>
    intro i
    rw [fold,cache_eq,put]
    exact add_nonneg (advance_nn hp.nn (ih _) _) (by split; exact hW _; exact le_rfl)

end Kasumi.Ray
#print axioms Kasumi.Ray.put_score
#print axioms Kasumi.Ray.shift_series
#print axioms Kasumi.Ray.fold_exact
#print axioms Kasumi.Ray.fold_nn
