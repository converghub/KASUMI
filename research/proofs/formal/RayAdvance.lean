import RayFast

/-! One companion action shifts a coefficient vector and adds a multiple of the input row. It multiplies the real score by d. -/
noncomputable section
namespace Kasumi.Ray
open Cut Finset PressureScan

variable {n m : ℕ} {x y z u w : ℝ} {c r : ℚ} {s s' : Ordering}
variable {A B : Mat ℚ n} {v : Vec ℝ n}
variable {T : Mat ℚ (n+1)} {V : Vec ℝ (n+1)}
variable {p f b : Vec ℚ (n+1)} {d : ℝ}

def powerVec (n : ℕ) (d : ℝ) : Vec ℝ n := fun j => d⁻¹^j.val
def score (f : Vec ℚ n) (d : ℝ) := ∑ i, (f i:ℝ)*powerVec n d i
def ahead (f : Vec ℚ (n+1)) : Vec ℚ (n+1) :=
  Fin.lastCases 0 (fun i => f i.succ)
def advance (p f : Vec ℚ (n+1)) : Vec ℚ (n+1) :=
  fun j => f 0*p j+ahead f j
structure Root (p : Vec ℚ (n+1)) (d : ℝ) : Prop where
  pos : 0<d
  nn : ∀ i, 0≤p i
  identity : score p d=d

theorem vec_pos (hd : 0<d) (i : Fin n) : 0<powerVec n d i := by
  unfold powerVec;positivity

theorem vec_step (hd : 0<d) (i : Fin n) :
    d*powerVec (n+1) d i.succ=powerVec (n+1) d i.castSucc := by
  simp [powerVec,pow_succ];field_simp;ring

theorem advance_nn (hp : ∀ i, 0≤p i) (hf : ∀ i, 0≤f i) (j : Fin (n+1)) :
    0≤advance p f j := by
  refine add_nonneg (mul_nonneg (hf 0) (hp j)) ?_
  cases j using Fin.lastCases
  · simp [ahead]
  simp [ahead,hf]

theorem advance_score (hp : Root p d) (f : Vec ℚ (n+1)) :
    score (advance p f) d=d*score f d := by
  have he : score (advance p f) d=(f 0:ℝ)*score p d+score (ahead f) d := by
    simp only [score,advance,Rat.cast_add,Rat.cast_mul,add_mul,mul_assoc,
      Finset.sum_add_distrib,Finset.mul_sum]
  rw [he,hp.identity,score,Fin.sum_univ_castSucc,score,
    Fin.sum_univ_succ (fun i => (f i:ℝ)*powerVec (n+1) d i)]
  simp only [ahead,Fin.lastCases_last,Fin.lastCases_castSucc,Rat.cast_zero,zero_mul,add_zero,
    mul_add,Finset.mul_sum]
  have hv : powerVec (n+1) d 0=1 := by simp [powerVec]
  rw [hv,mul_one,mul_comm (f 0:ℝ)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm d,vec_step hp.pos]

end Kasumi.Ray
#print axioms Kasumi.Ray.vec_pos
#print axioms Kasumi.Ray.vec_step
#print axioms Kasumi.Ray.advance_nn
#print axioms Kasumi.Ray.advance_score
