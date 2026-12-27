import RayDrop

/-! At most n pivots decide a strict inequality or an exact tie without requiring irreducibility. -/
noncomputable section
namespace Kasumi.Ray
open Cut Finset PressureScan

variable {n m : ℕ} {x y z u w : ℝ} {c r : ℚ} {s s' : Ordering}
variable {A B : Mat ℚ n} {v : Vec ℝ n}
variable {T : Mat ℚ (n+1)} {V : Vec ℝ (n+1)}

def finalRow (T : Mat ℚ (n+1)) (r : ℚ) : Ordering :=
  if ∀ i : Fin n, T 0 i.succ=0 then cmp (T 0 0) r else .gt

theorem lone (h : AllSign T r V s) (hv : 0<V 0) (hh : ∀ i : Fin n, T 0 i.succ=0) :
    cmp (T 0 0) r=s := by
  have ht := h 0
  rw [err,action,Fin.sum_univ_succ] at ht
  simp only [hh,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero,←sub_mul] at ht
  exact unique (compare_real _ _) (unmul ht hv)

theorem terminal (h : Good T) (hr : r≤T 0 0) (hV : ∀ i, 0<V i)
    (hs : AllSign T r V s) : finalRow T r=s := by
  unfold finalRow
  split
  · exact lone hs (hV _) ‹_›
  rename_i ha
  push_neg at ha
  obtain ⟨i,hi⟩ := ha
  have hh : 0 < ∑ j : Fin n, (T 0 j.succ:ℝ)*V j.succ :=
    Finset.sum_pos' (fun j _ => mul_nonneg (by exact_mod_cast h 0 j.succ) (hV _).le)
      ⟨i,Finset.mem_univ _,mul_pos (by exact_mod_cast lt_of_le_of_ne (h _ _) (Ne.symm hi)) (hV _)⟩
  refine unique (x:=err T r V 0) ?_ (hs 0)
  rw [Sign,err,action,Fin.sum_univ_succ,add_sub_right_comm,←sub_mul]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hr)) (hV 0).le) hh

def decideRows (r : ℚ) : (n : ℕ) → Mat ℚ n → Ordering
  | 0, _ => .eq
  | 1,T => cmp (T 0 0) r
  | m+2,T =>
    if T 0 0<r then decideRows r (m+1) (tabulate (cut T r)).get else finalRow T r

theorem exact_decision (hn : 0<n) (h : Good A) (hv : ∀ i, 0<v i) (hs : AllSign A r v s) :
    decideRows r n A=s := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact lone hs (hv _) (fun i => Fin.elim0 i)
    | succ m =>
      rw [decideRows]
      split
      · rename_i hr
        rw [tabulate_eq]
        exact ih (by omega) (keep h hr) (fun i => hv i.succ) (consistent h hr hs)
      exact terminal h (not_lt.mp ‹_›) hv hs

end Kasumi.Ray
#print axioms Kasumi.Ray.lone
#print axioms Kasumi.Ray.terminal
#print axioms Kasumi.Ray.exact_decision
