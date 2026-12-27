import RayFrame

/-! Displacement rank at most two is invariant at every positive pivot. -/
noncomputable section
namespace Kasumi.Ray
open Cut Finset PressureScan

variable {n m : ℕ} {x y z u w : ℝ} {c r : ℚ} {s s' : Ordering}
variable {A B : Mat ℚ n} {v : Vec ℝ n}
variable {T : Mat ℚ (n+1)} {V : Vec ℝ (n+1)}
variable {G : PairRows (n+1)}

theorem pivot (h : Tracks G T r) : tile G 0 0 =r-T 0 0 := by rw [h.first];simp [Z]

theorem update (h : Tracks G T r) (hp : 0<tile G 0 0) (i j : Fin n) :
    tile (next G) i j=Z (cut T r) r i j-
      (Z T r i.castSucc j.castSucc-Z T r i.castSucc 0*Z T r 0 j.castSucc/Z T r 0 0) := by
  rw [next_tile _ hp.ne',h.main,h.side,h.first,h.side,h.first,h.side,cut_Z]
  ring

theorem retains {T : Mat ℚ (n+2)} {G : PairRows (n+2)}
    (h : Tracks G T r) (hp : 0<tile G 0 0) : Tracks (next G) (cut T r) r := by
  have hc : Z T r 0 0≠0 := (h.first 0 ▸ hp : 0<Z T r 0 0).ne'
  constructor
  · intro j
    rw [update h hp,Fin.castSucc_zero,mul_div_cancel_left₀ _ hc,sub_self,sub_zero]
  · intro i
    rw [update h hp,Fin.castSucc_zero,mul_div_cancel_right₀ _ hc,sub_self,sub_zero]
  intro i j
  rw [update h hp,cut_Z T r i.castSucc j.castSucc]
  rfl

def packed (G : PairRows n) : PairRows n :=
  ⟨(cache G.a).get,(cache G.b).get,(cache G.c).get,(cache G.d).get⟩

theorem packed_eq (G : PairRows n) : packed G=G := by simp [packed,cache_eq]

end Kasumi.Ray
#print axioms Kasumi.Ray.pivot
#print axioms Kasumi.Ray.update
#print axioms Kasumi.Ray.retains
#print axioms Kasumi.Ray.packed_eq
