import RayBright

/-! Recover a rational positive root from an exact observation tie by the same four-vector recursion used for trichotomy. -/
noncomputable section
namespace Kasumi.Ray
open Cut Finset PressureScan

variable {n m : ℕ} {x y z u w : ℝ} {c r : ℚ} {s s' : Ordering}
variable {A B : Mat ℚ n} {v : Vec ℝ n}
variable {T : Mat ℚ (n+1)} {V : Vec ℝ (n+1)}
variable {p f b : Vec ℚ (n+1)} {d : ℝ}
variable {W : ℕ → ℚ}

def number (p : Vec ℚ (n+2)) (W : ℕ → ℚ) (k : ℕ) (r : ℚ) : ℚ :=
  getRatio n (packed (rows p (fold p W (k+1) 0).get r))

theorem recover_root {p : Vec ℚ (n+2)} {k : ℕ} (hp : Root p d)
    (hb : ∀ i, 0<p i) (hW : ∀ i, 0≤W i) (hk : n+2≤k) (he : 0<W k)
    (hh : (∑ i∈Finset.range (k+1), (W i:ℝ)*d^i)=(r:ℝ)) :
    (number p W k r:ℝ)=d := by
  let b := (fold p W (k+1) 0).get
  have hf (i) : 0<b i :=
    active hp hb hW (h:=k) (by omega) (by simpa using he) i (Or.inr (by omega))
  have hm := eigen hp (fold_nn hp hW (k+1) 0) (fold_exact hp W (k+1) 0)
  have hr : polynomialAt W (k+1) 0 d=(r:ℝ) := hh
  have hz : AllSign (stack p b (n+1)) r (powerVec (n+2) d) .eq := by
    intro i
    rw [Sign,err,show action (stack p b (n+1)) (powerVec (n+2) d) i=
      polynomialAt W (k+1) 0 d*powerVec (n+2) d i from hm.act i,hr,sub_self]
  rw [number,packed_eq]
  exact recover (generates p b r) (entire hb hf _) (vec_pos hp.pos) hz (vec_step hp.pos)

end Kasumi.Ray
#print axioms Kasumi.Ray.recover_root
