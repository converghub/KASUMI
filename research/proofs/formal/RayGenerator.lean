import RayTower

/-! A nonzero polynomial with nonnegative coefficients can be compared at a positive companion root using only four rational vectors. The zero polynomial is allowed too. -/
noncomputable section
namespace Kasumi.Ray
open Cut Finset PressureScan

variable {n m : ℕ} {x y z u w : ℝ} {c r : ℚ} {s s' : Ordering}
variable {A B : Mat ℚ n} {v : Vec ℝ n}
variable {T : Mat ℚ (n+1)} {V : Vec ℝ (n+1)}
variable {p f b : Vec ℚ (n+1)} {d : ℝ}
variable {W : ℕ → ℚ}

def rows (p f : Vec ℚ (n+1)) (r : ℚ) : PairRows (n+1) :=
  let (u,v) := edge p f n
  ⟨fun i => if i=0 then 1 else 0,
   fun j => (if 0=j then r else 0)-u.get j,
   fun i => if i=0 then 0 else -v i,
   Fin.cases 1 (fun j => -p j.castSucc)⟩

theorem generates (p f : Vec ℚ (n+1)) (r : ℚ) :
    Tracks (rows p f r) (stack p f n) r := by
  have hh := edges p f n
  constructor
  · intro j
    simp [rows,tile,hh.1,Z]
  · intro i
    by_cases h : i=0
    · simp [rows,tile,hh.1,Z,h]
    simp [rows,tile,hh.2,Z,h]
  intro i j
  simp only [tile,rows,hh.2,Z,Fin.succ_ne_zero,if_false,Fin.cases_succ,
    Fin.succ_inj,Fin.castSucc_inj,link p f i,advance,ahead,Fin.lastCases_castSucc]
  ring

theorem eigen (hp : Root p d) (hf : ∀ j, 0≤f j)
    (he : score f d=x*powerVec (n+1) d (Fin.last n)) :
    Mode (stack p f n) (powerVec (n+1) d) x := by
  refine ⟨stack_nn hp hf n,fun i => ?_⟩
  change score (stack p f n i) d=_
  induction i using Fin.reverseInduction with
  | last => rw [floor_row,he]
  | cast i ih =>
    rw [link,advance_score hp,ih,mul_left_comm,vec_step hp.pos]

def signAt (p : Vec ℚ (n+1)) (W : ℕ → ℚ) (k : ℕ) (r : ℚ) : Ordering :=
  fast (n+1) (packed (rows p (fold p W k 0).get r))

theorem correct (hp : Root p d) (hW : ∀ j, 0≤W j) (k : ℕ) (r : ℚ) :
    Rel (signAt p W k r) (∑ i∈Finset.range k, (W i:ℝ)*d^i) (r:ℝ) := by
  rw [signAt,packed_eq]
  have he := eigen hp (fold_nn hp hW k 0) (fold_exact hp W k 0)
  exact quick (generates _ _ _) he (vec_pos hp.pos)

end Kasumi.Ray
#print axioms Kasumi.Ray.generates
#print axioms Kasumi.Ray.eigen
#print axioms Kasumi.Ray.correct
