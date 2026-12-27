import RayGenerator

/-! When the rank-two test ties, its last two rows determine the positive geometric ratio exactly. No eigenvectors are computed numerically. -/
noncomputable section
namespace Kasumi.Ray
open Cut Finset PressureScan

variable {n m : ℕ} {x y z u w : ℝ} {c r : ℚ} {s s' : Ordering}
variable {A B : Mat ℚ n} {v : Vec ℝ n}
variable {T : Mat ℚ (n+1)} {V : Vec ℝ (n+1)}

def getRatio : (n : ℕ) → PairRows (n+2) → ℚ
  | 0,G => -tile G 0 1/tile G 0 0
  | n+1,G => getRatio n (packed (next G))

def Bright (A : Mat ℚ n) := ∀ i j, 0<A i j

theorem dim (h : Bright A) : Good A := fun i j => (h i j).le

theorem open_pivot {A : Mat ℚ (n+2)} {v : Vec ℝ (n+2)}
    (h : Bright A) (hv : ∀ i, 0<v i) (hs : AllSign A r v .eq) :
    A 0 0<r := by
  by_contra! he
  have ht := terminal (dim h) he hv hs
  have hh : ¬(∀ i : Fin (n+1), A 0 i.succ=0) :=
    fun h₀ => (h 0 (0:Fin (n+1)).succ).ne' (h₀ 0)
  simp [finalRow,hh] at ht

theorem stays (h : Bright T) (hr : T 0 0<r) : Bright (cut T r) := by
  intro i j
  exact add_pos (h _ _) (mul_pos (div_pos (h _ _) (sub_pos.mpr hr)) (h _ _))

theorem two {G : PairRows 2} {A : Mat ℚ 2} {v : Vec ℝ 2}
    (ht : Tracks G A r) (hp : A 0 0<r) (hs : AllSign A r v .eq) :
    (getRatio 0 G:ℝ)*v 1=v 0 := by
  have hh : 0<(r:ℝ)-(A 0 0:ℝ) := sub_pos.mpr (by exact_mod_cast hp)
  have he := hs 0
  rw [Sign,err,action,Fin.sum_univ_two] at he
  rw [getRatio,pivot ht,ht.first]
  simp only [Z,zero_ne_one,if_false,zero_sub,neg_neg,Rat.cast_div,Rat.cast_sub]
  field_simp
  linarith only [he]

theorem recover {A : Mat ℚ (n+2)} {G : PairRows (n+2)} {v : Vec ℝ (n+2)}
    (ht : Tracks G A r) (hb : Bright A) (hv : ∀ i, 0<v i)
    (hs : AllSign A r v .eq)
    (hx : ∀ i : Fin (n+1), x*v i.succ=v i.castSucc) :
    (getRatio n G:ℝ)=x := by
  induction n with
  | zero =>
    have he := two ht (open_pivot hb hv hs) hs
    exact mul_right_cancel₀ (hv 1).ne' (he.trans (hx 0).symm)
  | succ n ih =>
    have hp := open_pivot hb hv hs
    have hh : 0<tile G 0 0 := by rw [pivot ht];exact sub_pos.mpr hp
    rw [getRatio,packed_eq]
    refine ih (retains ht hh) (stays hb hp) (fun i => hv i.succ)
      (consistent (dim hb) hp hs) (fun i => ?_)
    exact hx i.succ

end Kasumi.Ray
#print axioms Kasumi.Ray.dim
#print axioms Kasumi.Ray.open_pivot
#print axioms Kasumi.Ray.stays
#print axioms Kasumi.Ray.two
#print axioms Kasumi.Ray.recover
