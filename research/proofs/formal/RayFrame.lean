import RayMode

/-! Two outer products encode the shift displacement of the threshold matrix. The diagonal is always included in the displacement. -/
noncomputable section
namespace Kasumi.Ray
open Cut Finset PressureScan

variable {n m : ℕ} {x y z u w : ℝ} {c r : ℚ} {s s' : Ordering}
variable {A B : Mat ℚ n} {v : Vec ℝ n}
variable {T : Mat ℚ (n+1)} {V : Vec ℝ (n+1)}

structure PairRows (n : ℕ) where
  a : Vec ℚ n
  b : Vec ℚ n
  c : Vec ℚ n
  d : Vec ℚ n

def tile (G : PairRows n) (i j : Fin n) := G.a i*G.b j + G.c i*G.d j
def Z (A : Mat ℚ n) (r : ℚ) (i j : Fin n) := (if i=j then r else 0)-A i j

structure Tracks (G : PairRows (n+1)) (A : Mat ℚ (n+1)) (r : ℚ) : Prop where
  first : ∀ j, tile G 0 j=Z A r 0 j
  side : ∀ i, tile G i 0=Z A r i 0
  main : ∀ i j : Fin n,
    tile G i.succ j.succ=Z A r i.succ j.succ-Z A r i.castSucc j.castSucc

def next (G : PairRows (n+1)) : PairRows n :=
  let p := tile G 0 0
  ⟨fun i => tile G i.castSucc 0,
   fun j => tile G 0 j.castSucc/p,
   fun i => G.a 0*G.c i.succ-G.c 0*G.a i.succ,
   fun j => (G.b 0*G.d j.succ-G.d 0*G.b j.succ)/p⟩

theorem next_tile (G : PairRows (n+1)) (h : tile G 0 0≠0) (i j : Fin n) :
    tile (next G) i j=tile G i.castSucc 0 * tile G 0 j.castSucc/tile G 0 0+
      tile G i.succ j.succ-tile G i.succ 0 * tile G 0 j.succ/tile G 0 0 := by
  unfold tile next at *
  dsimp only [tile]
  field_simp
  ring

theorem cut_Z (T : Mat ℚ (n+1)) (r : ℚ) (i j : Fin n) :
    Z (cut T r) r i j=Z T r i.succ j.succ-Z T r i.succ 0*Z T r 0 j.succ/Z T r 0 0 := by
  simp [Z,cut,div_eq_mul_inv,Ne.symm (Fin.succ_ne_zero j)];ring

end Kasumi.Ray
#print axioms Kasumi.Ray.next_tile
#print axioms Kasumi.Ray.cut_Z
