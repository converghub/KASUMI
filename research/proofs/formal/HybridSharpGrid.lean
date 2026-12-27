import HybridSharpProduct

/-! At a fixed total clock only a single nonzero step attains the sharp share of the original width. -/
noncomputable section
namespace Kasumi.HybridSharp
open BuriedFV PressureBox InstrumentReview

variable (n : ℕ) {X : List ℝ} {x u v m r : ℝ}

theorem origin (u : ℝ) : rational n u 0 = 1 := by
  simp [rational,numerator,at_start]

theorem one_nonzero (w : Small X) (hm : m=0 ∨ m∈X) (hs : X.sum=m) (u : ℝ) :
    mult n u X = rational n u m := by
  induction X generalizing m with
  | nil =>
    simp only [List.sum_nil] at hs
    rw [←hs,origin]
    rfl
  | cons x X ih =>
    have hx := w.nonneg x List.mem_cons_self
    have hX := drop_head w
    rw [mult_cons]
    rw [List.sum_cons] at hs
    by_cases e : x=m
    · rw [e,ih hX (m:=0) (Or.inl rfl) (by linarith only [hs,e]),origin,mul_one]
    have hm' : m=0 ∨ m∈X :=
      hm.imp_right (fun h => (List.mem_cons.mp h).resolve_left (Ne.symm e))
    have hm₀ : m≤X.sum := by
      rcases hm' with h|h
      · rw [h]
        exact List.sum_nonneg hX.nonneg
      exact List.single_le_sum hX.nonneg _ h
    have he : x=0 := by linarith only [hs,hm₀,hx]
    rw [he,origin,one_mul]
    exact ih hX hm' (by linarith only [he,hs])

theorem room (w : Small X) (ht : 0<X.sum) (hm : m≤X.sum) :
    m*P X (n+1) < whole n X := by
  exact (mul_lt_mul_of_pos_right
    (show m<1-2*X.sum by linarith only [w.upper,hm]) (Ppos w _ ht)).trans_le (whole_floor n w)

theorem compensated (w : Small X) (ha : 0≤u) (hb : u≤v) (hc : v≤1)
    (hm : m=0 ∨ m∈X) (hq : v-u=m*r) :
    mult n v X - mult n u X + (X.sum-m)*r*(whole n X-m*P X (n+1)) ≤
      X.sum*r*whole n X := by
  have h := omit_one n w ha hb hc hm
  unfold excess at h
  rw [hq] at h
  linarith only [h]

theorem sharp_slice (w : Small X) (ht : 0<X.sum) (ha : 0≤u) (hb : u≤v) (hc : v≤1)
    (hm : m=0 ∨ m∈X) (hr : 0<r) (hq : v-u=m*r) :
    mult n v X - mult n u X ≤ X.sum*r*whole n X ∧
    (mult n v X - mult n u X = X.sum*r*whole n X ↔ X.sum=m) := by
  have h := compensated n w ha hb hc hm hq
  have hm₀ : m≤X.sum := by
    rcases hm with e|e
    · rw [e]
      exact ht.le
    exact List.single_le_sum w.nonneg _ e
  rcases hm₀.eq_or_lt with he|he
  · have id : mult n v X - mult n u X = X.sum*r*whole n X := by
      rw [whole,one_nonzero n w hm he.symm,one_nonzero n w hm he.symm,
        one_nonzero n w hm he.symm,one_nonzero n w hm he.symm,local_affine n m u v,
        hq,he]
    exact ⟨id.le,iff_of_true id he.symm⟩
  have gap := mul_pos (mul_pos (sub_pos.mpr he) hr) (sub_pos.mpr (room n w ht he.le))
  have hlt : mult n v X - mult n u X < X.sum*r*whole n X := by linarith only [h,gap]
  exact ⟨hlt.le,iff_of_false hlt.ne he.ne'⟩

theorem sharp_grid (w : Small X) (ht : 0<X.sum) (hn : 1≤n) (hm : m∈X) :
    cappedGap n m X ≤ X.sum*|stepDiff n| *whole n X ∧
    (cappedGap n m X = X.sum*|stepDiff n| *whole n X ↔ X.sum=m) := by
  have hm₀ := w.nonneg m hm
  obtain ⟨ha,hb,hc⟩ := coefficient_limits n hm₀ (by linarith only [point w hm])
  exact sharp_slice n w ht ha hb hc (Or.inr hm) (abs_pos.mpr (difference_ne hn))
    (coefficient_width n hm₀)

end Kasumi.HybridSharp
#print axioms Kasumi.HybridSharp.origin
#print axioms Kasumi.HybridSharp.one_nonzero
#print axioms Kasumi.HybridSharp.room
#print axioms Kasumi.HybridSharp.compensated
#print axioms Kasumi.HybridSharp.sharp_slice
#print axioms Kasumi.HybridSharp.sharp_grid
