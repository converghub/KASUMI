import RayExtract

/-! Any active coefficient of degree at least the matrix dimension makes every entry positive. Lower coefficients may vanish. -/
noncomputable section
namespace Kasumi.Ray
open Cut Finset PressureScan

variable {n m : ℕ} {x y z u w : ℝ} {c r : ℚ} {s s' : Ordering}
variable {A B : Mat ℚ n} {v : Vec ℝ n}
variable {T : Mat ℚ (n+1)} {V : Vec ℝ (n+1)}
variable {p f b : Vec ℚ (n+1)} {d : ℝ}
variable {W : ℕ → ℚ}

theorem ahead_nn (hf : ∀ i, 0≤f i) (i : Fin (n+1)) : 0≤ahead f i := by
  cases i using Fin.lastCases
  · simp [ahead]
  simp [ahead,hf]

theorem active (hp : Root p d) (hb : ∀ i, 0<p i) (hW : ∀ i, 0≤W i)
    {k j h : ℕ} (h₀ : h<k) (hh : 0<W (j+h)) (i : Fin (n+1))
    (hi : h+i.val=n ∨ n<h) : 0<(fold p W k j).get i := by
  induction k generalizing h j i with
  | zero => omega
  | succ k ih =>
    rw [fold,cache_eq,put]
    have hs := fold_nn hp hW k (j+1)
    cases h with
    | zero =>
      have he : i=Fin.last n := Fin.ext (by rw [Fin.val_last];omega)
      rw [if_pos he]
      exact add_pos_of_nonneg_of_pos (advance_nn hp.nn hs _) hh
    | succ h =>
      have hw : 0<W (j+1+h) := by rw [show j+1+h=j+(h+1) by omega];exact hh
      apply add_pos_of_pos_of_nonneg _ (by split;exact hW _;exact le_rfl)
      rw [advance]
      by_cases hn : n≤h
      · exact add_pos_of_pos_of_nonneg (mul_pos (ih (by omega) hw 0 (by simp;omega)) (hb i))
          (ahead_nn hs _)
      refine add_pos_of_nonneg_of_pos (mul_nonneg (hs _) (hp.nn _)) ?_
      cases i using Fin.lastCases with
      | last => rw [Fin.val_last] at hi;omega
      | cast i =>
        rw [ahead,Fin.lastCases_castSucc]
        exact ih (by omega) hw _ (by rw [Fin.val_succ];change h+1+i.val=n ∨ n<h+1 at hi;omega)

theorem entire (hb : ∀ i, 0<p i) (hf : ∀ i, 0<f i) (m : ℕ) :
    ∀ i j, 0<stack p f m i j := by
  induction m with
  | zero => exact fun _ => hf
  | succ m ih =>
    intro i j
    cases i using Fin.cases with
    | zero =>
      rw [stack,Fin.cons_zero,advance]
      exact add_pos_of_pos_of_nonneg (mul_pos (ih 0 0) (hb j))
        (ahead_nn (fun k => (ih 0 k).le) _)
    | succ i => rw [stack,Fin.cons_succ];exact ih _ _

end Kasumi.Ray
#print axioms Kasumi.Ray.ahead_nn
#print axioms Kasumi.Ray.active
#print axioms Kasumi.Ray.entire
