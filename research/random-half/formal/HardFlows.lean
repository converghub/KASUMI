import Section

/-! Explicit hard inputs for single-cell randomized observation.
The column pair is joined by one unit of flux per row. The second
construction sends one unit from each even row to the next odd row. -/
noncomputable section
namespace Kasumi.Grid

def spike (m : ℕ) (j : Fin m) (v : Cell (2*m) (2*m)) : ℝ :=
  if v.2.val = j.val then 1 else if v.2.val = j.val + m then -1 else 0

private theorem line_in {n : ℕ} (q : ℕ → ℝ) (h0 : q 0 = 0) (hn : q n = 0)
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

private def stream {n : ℕ} (u v : ℕ → ℝ) : Face n n → ℝ :=
  Sum.elim (fun p => u (p.2.val + 1)) (fun p => v (p.1.val + 1))

private theorem stream_div {n : ℕ} (u v : ℕ → ℝ)
    (hu : u 0 = 0) (hu' : u n = 0) (hv : v 0 = 0) (hv' : v n = 0)
    (i : Cell n n) :
    div (unitGrid n n) (stream u v) i =
      (u (i.2.val + 1) - u i.2.val) + (v (i.1.val + 1) - v i.1.val) := by
  obtain ⟨a,b⟩ := i
  rw [div,Fintype.sum_sum_type,Fintype.sum_prod_type_right,Fintype.sum_prod_type]
  simp only [unitGrid,mesh,stream,Sum.elim_inl,Sum.elim_inr,id_eq,Prod.mk.injEq,
    Finset.sum_sub_distrib]
  congr 1
  · simp only [ite_and,Fintype.sum_ite_eq',line_in u hu hu']
  · have hc (j k : Fin n) : (j = a ∧ k = b) ↔ (k = b ∧ j = a) := and_comm
    simp only [hc,ite_and,Fintype.sum_ite_eq',line_in v hv hv']

private theorem stream_fits {n : ℕ} (u v : ℕ → ℝ)
    (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1) : Fits (unitGrid n n) (stream u v) := by
  rintro (p|p)
  · exact hu _
  · exact hv _

variable {m : ℕ}

theorem spike_fits (hm : 0 < m) (j : Fin m) :
    ∃ f, Fits (unitGrid (2*m) (2*m)) f ∧ div (unitGrid (2*m) (2*m)) f = spike m j := by
  let u : ℕ → ℝ := fun i => if j.val < i ∧ i ≤ j.val + m then 1 else 0
  refine ⟨stream u 0, stream_fits u 0 (fun i => ?_) (by simp), ?_⟩
  · dsimp [u]
    split <;> simp
  · funext i
    rw [stream_div u 0 (by simp [u]) (by simp [u,show ¬ 2*m ≤ j.val + m by omega]) rfl rfl]
    simp only [u,spike,Pi.zero_apply, sub_zero,add_zero]
    split_ifs <;> first | omega | norm_num

theorem spike_total (hm : 0 < m) (j : Fin m) :
    total (slab (2*m) (2*m) m) (spike m j) = ((2*m : ℕ) : ℝ) := by
  unfold total slab
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  have key (i : Fin (2*m)) (k : Fin (2*m)) :
      (if k.val < m then spike m j (i,k) else 0) =
      (if k = (⟨j.val,by omega⟩ : Fin (2*m)) then (1:ℝ) else 0) := by
    simp only [spike,Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  simp only [key, Fintype.sum_ite_eq',Finset.sum_const,Finset.card_fin,nsmul_eq_mul,mul_one]

theorem balanced_fits (hm : 0 < m) :
    ∃ f, Fits (unitGrid (2*m) (2*m)) f ∧
      (∀ i, |div (unitGrid (2*m) (2*m)) f i| = 1) ∧
      total (slab (2*m) (2*m) m) (div (unitGrid (2*m) (2*m)) f) = 0 := by
  let v : ℕ → ℝ := fun i => if i % 2 = 1 then 1 else 0
  refine ⟨stream 0 v, stream_fits 0 v (by simp) (fun i => ?_), ?_, ?_⟩
  · dsimp [v]
    split <;> simp
  · intro i
    rw [stream_div 0 v rfl rfl (by simp [v]) (by simp [v])]
    simp only [Pi.zero_apply,sub_zero,zero_add,v]
    split_ifs <;> first | omega | simp
  · rw [unitGrid,slab_flux zero_le_one zero_le_one hm (by omega)]
    simp [stream]

end Kasumi.Grid

#print axioms Kasumi.Grid.spike_fits
#print axioms Kasumi.Grid.spike_total
#print axioms Kasumi.Grid.balanced_fits
