import LargeLowerEnvelope

/-! Fixed-size moment comparison, uniform over every level, with no L1 term. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset
namespace Potential
open Tilt Real
variable {I : Type} [DecidableEq I] {σ : I → I} {i j : I} {f g : I → ℝ}

theorem bounded (hs : Function.Involutive σ) (S : Finset I) :
    ∀ (U : Finset I), (∀ i ∈ U, σ i ∈ U) → ∀ g : I → ℝ, (∀ i ∈ U, g i ≠ 0 → i ∈ S) →
      (∀ i, g (σ i) = -g i) → ∀ k, Z U k g ≤ U.card.choose k * cap U.card (energy U g) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro U hu g hS hg k
    cases k with
    | zero =>
      rw [zero,Nat.choose_zero_right,Nat.cast_one,one_mul]
      exact base _ (energy_pos _ _)
    | succ k =>
      by_cases h : ∀ i ∈ U, g i = 0
      · calc
          Z U (k+1) g = (U.card.choose (k+1):ℝ) := by
            rw [vanish U (k+1) (g:=fun _ => 0) h]
            simp [Z,mass,wt]
          _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) (base _ (energy_pos _ _))
      push_neg at h
      obtain ⟨i,hi,hg'⟩ := h
      have hn : i ≠ σ i := by
        intro he
        have hh := hg i
        rw [← he] at hh
        exact hg' (by linarith only [hh])
      let V := (U.erase i).erase (σ i)
      have hm : σ i ∈ U.erase i := mem_erase.mpr ⟨hn.symm,hu i hi⟩
      have hw : insert i (insert (σ i) V) = U := by
        unfold V
        rw [insert_erase hm,insert_erase hi]
      have hv (j : I) (hj : j ∈ V) : σ j ∈ V := by
        obtain ⟨h1,h2⟩ := mem_erase.mp hj
        obtain ⟨h3,h4⟩ := mem_erase.mp h2
        exact mem_erase.mpr ⟨hs.injective.ne h3,mem_erase.mpr
          ⟨fun e => h1 ((hs.eq_iff).mp e),hu j h4⟩⟩
      let u := fun j => if j = i ∨ j = σ i then 0 else g j
      have he (j : I) (hj : j ∈ V) : u j = g j :=
        if_neg (not_or.mpr ⟨(mem_erase.mp (mem_erase.mp hj).2).1,(mem_erase.mp hj).1⟩)
      have hus (j : I) : u (σ j) = -u j := by
        unfold u
        simp only [hg,hs.eq_iff,hs.injective.eq_iff,hs i,or_comm]
        split <;> simp
      have ht := ih (S.erase i) (erase_ssubset (hS i hi hg'))
      have h1 := ht V hv g (fun j hj h0 => mem_erase.mpr
        ⟨(mem_erase.mp (mem_erase.mp hj).2).1,
          hS j (mem_erase.mp (mem_erase.mp hj).2).2 h0⟩) hg k
      have h2 := ht U hu u (by
        intro j hj hj'
        have h0 : ¬(j = i ∨ j = σ i) := fun h0 => hj' (if_pos h0)
        rw [show u j = g j from if_neg h0] at hj'
        exact mem_erase.mpr ⟨(not_or.mp h0).1,hS j hj hj'⟩) hus (k+1)
      rw [← hw] at h2 ⊢
      exact reduce V (by simp [V]) (by simp [V]) hn k (hg i) he
        (if_pos (Or.inl rfl)) (if_pos (Or.inr rfl)) h1 h2

theorem moment [Fintype I] (hs : Function.Involutive σ) (hf : ∀ i, f (σ i) = -f i)
    (hn : 5000 ≤ Fintype.card I) (ht : energy univ f ≤ 30) (k : ℕ) :
    Z univ k f ≤ (Fintype.card I).choose k * exp (energy univ f/(999/1000) + 1/10000) := by
  have h := bounded hs univ univ (fun _ _ => mem_univ _) f (fun _ _ _ => mem_univ _) hf k
  rw [card_univ] at h
  exact h.trans (mul_le_mul_of_nonneg_left (charge hn (energy_pos _ _) ht) (Nat.cast_nonneg _))

end Potential

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Potential.moment
