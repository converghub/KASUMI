import ConeRoute

/-! A face-array lifting for mirrored data. A deterministic ramp
carries the mean, the broadening profiles carry the fluctuations. -/
noncomputable section
namespace Kasumi.Grid.Cone

private theorem incoming {n : ℕ} (q : ℕ → ℝ) (h0 : q 0 = 0) (hn : q n = 0)
    (j : Fin n) :
    (∑ i : Fin n, if next i = j then q (i.val + 1) else 0) = q j.val := by
  have key (i : Fin n) :
      (if next i = j then q (i.val + 1) else 0) =
      (if i.val + 1 = j.val then q j.val else 0) := by
    unfold next
    split
    · simp only [Fin.ext_iff]
      split
      · rename_i h; rw [h]
      · rfl
    · rw [if_neg (show i.val + 1 ≠ j.val by omega), show i.val + 1 = n by omega, hn]
      simp
  simp_rw [key]
  by_cases hz : j.val = 0
  · simp [hz,h0]
  let p : Fin n := ⟨j.val-1,by omega⟩
  have eq (i : Fin n) : i.val + 1 = j.val ↔ i = p := by
    rw [Fin.ext_iff]
    dsimp [p]
    omega
  simp_rw [eq]
  simp

def field {n : ℕ} (u v : ℕ → ℕ → ℝ) : Face n n → ℝ :=
  Sum.elim (fun p => u p.1.val (p.2.val+1)) (fun p => v (p.1.val+1) p.2.val)

theorem field_div {n : ℕ} (u v : ℕ → ℕ → ℝ)
    (hu : ∀ i < n, u i 0 = 0 ∧ u i n = 0)
    (hv : ∀ j < n, v 0 j = 0 ∧ v n j = 0)
    (i : Cell n n) :
    div (unitGrid n n) (field u v) i =
      u i.1.val (i.2.val+1) - u i.1.val i.2.val +
      (v (i.1.val+1) i.2.val - v i.1.val i.2.val) := by
  obtain ⟨a,b⟩ := i
  rw [div,Fintype.sum_sum_type,Fintype.sum_prod_type_right,Fintype.sum_prod_type]
  simp only [unitGrid,mesh,field,Sum.elim_inl,Sum.elim_inr,id_eq,Prod.mk.injEq,
    Finset.sum_sub_distrib]
  congr 1
  · simp only [ite_and,Fintype.sum_ite_eq',
      incoming (u a.val) (hu _ a.isLt).1 (hu _ a.isLt).2]
  · have hc (j k : Fin n) : (j = a ∧ k = b) ↔ (k = b ∧ j = a) := and_comm
    simp only [hc,ite_and,Fintype.sum_ite_eq']
    exact congrArg (_ - ·) (incoming (fun y => v y b.val) (hv _ b.isLt).1 (hv _ b.isLt).2 a)

variable {m : ℕ}

def W (e : Face (2*m) (2*m)) (s : HalfSite m) : ℝ :=
  field (H m s.1.val s.2.val) (V m s.1.val s.2.val) e

theorem W_div (s : HalfSite m) (i : Cell (2*m) (2*m)) :
    div (unitGrid (2*m) (2*m)) (fun e => W e s) i =
      if i.2.val < m then (if halfMap i = s then 1 else 0)
      else -(if halfMap i = s then 1 else 0) := by
  unfold W
  rw [field_div _ _ (fun x _ => H_wall _ _ _ x)
    (fun _ hj => V_wall s.1.isLt hj s.2.val), route_div s.1.isLt i.1.isLt i.2.isLt]
  obtain ⟨a,b⟩ := s
  simp only [halfMap,Prod.mk.injEq, Fin.ext_iff]
  by_cases h : i.2.val < m
  · rw [min_eq_left (show i.2.val ≤ 2*m-1-i.2.val by omega),if_pos h,if_pos h]
  · rw [min_eq_right (show 2*m-1-i.2.val ≤ i.2.val by omega),if_neg h,if_neg h]

def ramp (m : ℕ) (_ x : ℕ) : ℝ := (min x (2*m-x) : ℕ)

def avg (m : ℕ) : Face (2*m) (2*m) → ℝ := field (ramp m) 0

theorem avg_le (e : Face (2*m) (2*m)) : |avg m e| ≤ m := by
  rcases e with i|i
  · simp only [avg,field,Sum.elim_inl,ramp,Nat.abs_cast,Nat.cast_le]
    omega
  · simp [avg,field]

theorem avg_div (i : Cell (2*m) (2*m)) :
    div (unitGrid (2*m) (2*m)) (avg m) i = if i.2.val < m then 1 else -1 := by
  rw [avg,field_div _ _ (by simp [ramp]) (by simp)]
  simp only [Pi.zero_apply,sub_zero,add_zero,ramp]
  by_cases h : i.2.val < m
  · rw [min_eq_left (show i.2.val+1 ≤ 2*m-(i.2.val+1) by omega),
      min_eq_left (show i.2.val ≤ 2*m-i.2.val by omega),Nat.cast_add,Nat.cast_one,if_pos h]
    ring
  · rw [min_eq_right (show 2*m-(i.2.val+1) ≤ i.2.val+1 by omega),
      min_eq_right (show 2*m-i.2.val ≤ i.2.val by omega),
      show 2*m-i.2.val = 2*m-(i.2.val+1)+1 by omega, Nat.cast_add,Nat.cast_one,if_neg h]
    ring


private theorem linear {X E I : Type} [DecidableEq X] [Fintype E] [Fintype I]
    (G : Net X E) (u : E → I → ℝ) (v : E → ℝ) (y : I → ℝ) (t : ℝ) (p : X) :
    div G (fun e => (∑ s, u e s * y s) + v e * t) p =
      (∑ s, div G (fun e => u e s) p * y s) + div G v p * t := by
  unfold div
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := I)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hs : G.src e = p <;> by_cases ht : G.dst e = p <;>
    simp [hs,ht]
  ring

theorem lift_input (t : ℝ) (r : HalfSite m → ℝ) (hr : ∀ i, |r i| ≤ 1)
    (hW : ∀ e, |∑ s, W e s * (r s - t)| + m * |t| ≤ 1) :
    Input (unitGrid (2*m) (2*m)) (mirror r) := by
  refine ⟨⟨fun e => (∑ s, W e s * (r s - t)) + avg m e * t,?_,?_⟩,?_⟩
  · intro e
    have cap : (unitGrid (2*m) (2*m)).cap e = 1 := by rcases e with i|i <;> rfl
    rw [cap]
    refine (abs_add_le _ _).trans ((add_le_add le_rfl ?_).trans (hW e))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (avg_le e) (abs_nonneg _)
  · funext i
    rw [linear _ W (avg m) (fun s => r s - t) t i, avg_div,mirror]
    simp_rw [W_div]
    by_cases h : i.2.val < m
    · simp [h,ite_mul]
    · simp [h,ite_mul,Finset.sum_neg_distrib]
      ring
  · intro i
    unfold mirror
    split
    · exact hr _
    · rw [abs_neg]; exact hr _

end Kasumi.Grid.Cone
