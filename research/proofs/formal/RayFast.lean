import RayTrace

/-! The rank-two recursion returns exactly the dense trichotomy, including zero or negative pivots and disconnected rows. -/
noncomputable section
namespace Kasumi.Ray
open Cut Finset PressureScan

variable {n m : ℕ} {x y z u w : ℝ} {c r : ℚ} {s s' : Ordering}
variable {A B : Mat ℚ n} {v : Vec ℝ n}
variable {T : Mat ℚ (n+1)} {V : Vec ℝ (n+1)}
variable {G : PairRows (n+1)}

def finish (G : PairRows (n+1)) :=
  if ∀ i : Fin n, tile G 0 i.succ=0 then cmp 0 (tile G 0 0) else .gt

def fast : (n : ℕ) → PairRows n → Ordering
  | 0,_ => .eq
  | 1,G => cmp 0 (tile G 0 0)
  | n+2,G => if 0<tile G 0 0 then fast (n+1) (packed (next G)) else finish G

theorem offset (x y : ℚ) : cmp 0 (y-x)=cmp x y := by
  simp only [cmp,sub_pos,sub_neg]

theorem finish_eq (h : Tracks G T r) : finish G=finalRow T r := by
  rw [finish,finalRow,pivot h,offset]
  have he (i : Fin n) : tile G 0 i.succ=0 ↔ T 0 i.succ=0 := by
    rw [h.first]
    simp [Z,Ne.symm (Fin.succ_ne_zero i)]
  simp_rw [he]

theorem shortcut (h : Tracks G T r) : fast (n+1) G=decideRows r (n+1) T := by
  induction n with
  | zero => rw [fast,decideRows,pivot h,offset]
  | succ m ih =>
    rw [fast,decideRows]
    split
    · rename_i hp
      have hl := sub_pos.mp ((pivot h) ▸ hp : 0<r-T 0 0)
      rw [if_pos hl,packed_eq,tabulate_eq]
      exact ih (retains h hp)
    rename_i hp
    have hl : ¬T 0 0<r := fun hv => hp (by rw [pivot h];exact sub_pos.mpr hv)
    rw [if_neg hl,finish_eq h]

theorem quick (h : Tracks G T r) (hb : Mode T V x) (hv : ∀ i, 0<V i) :
    Rel (fast (n+1) G) x (r:ℝ) := by
  rw [shortcut h]
  exact result hb (by omega) hv _

end Kasumi.Ray
#print axioms Kasumi.Ray.offset
#print axioms Kasumi.Ray.finish_eq
#print axioms Kasumi.Ray.shortcut
#print axioms Kasumi.Ray.quick
