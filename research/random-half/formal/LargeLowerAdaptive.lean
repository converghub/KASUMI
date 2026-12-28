import LargeLowerSlice

/-! A revealed coordinate is an arbitrary function of one population sign.
After a repeated label the proof consumes a dummy fresh sign. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset

open OrderLaw.Oracle (Reads)
variable {I V : Type} [DecidableEq I] {k p q : ℕ}

def OneSign (r : Finset I → V → ℝ) : Prop :=
  ∀ v, ∃ i, ∀ A B, (i ∈ A ↔ i ∈ B) → r A v = r B v

theorem OneSign.fix {r : Finset I → V → ℝ} (hr : OneSign r) (i : I) :
    OneSign (fun A => r (insert i A)) := by
  intro v
  obtain ⟨j,hj⟩ := hr v
  refine ⟨j,fun A B h => hj _ _ ?_⟩
  simp only [mem_insert,h]

theorem split_step {a : (V → ℝ) → ℝ} (ha : Reads (k+1) a)
    {r : Finset I → V → ℝ} (hr : OneSign r) {U : Finset I} (hu : U.Nonempty) :
    ∃ i ∈ U, ∃ b d : (V → ℝ) → ℝ, Reads k b ∧ Reads k d ∧
      (∀ A ⊆ U.erase i, a (r A) = b (r A)) ∧
      (∀ A ⊆ U.erase i, a (r (insert i A)) = d (r (insert i A))) := by
  rw [Reads] at ha
  rcases ha with hc|⟨v,g,hg,he⟩
  · obtain ⟨i,hi⟩ := hu
    have hh : Reads k a := by cases k <;> rw [Reads]; exact hc; exact Or.inl hc
    exact ⟨i,hi,a,a,hh,hh,fun _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨j,hj⟩ := hr v
  obtain ⟨i,hi,hs⟩ : ∃ i ∈ U, j ∉ U.erase i := by
    by_cases hj : j ∈ U
    · exact ⟨j,hj,by simp⟩
    obtain ⟨i,hi⟩ := hu
    exact ⟨i,hi,fun hh => hj (mem_of_mem_erase hh)⟩
  refine ⟨i,hi,g (r ∅ v),g (r {i} v),hg _,hg _,?_,?_⟩
  · intro A hA
    have h : j ∉ A := fun h => hs (hA h)
    rw [he,hj A ∅ (by simp [h])]
  intro A hA
  have h : j ∉ A := fun h => hs (hA h)
  rw [he,hj (insert i A) {i} (by simp [h])]

theorem mass_step (U : Finset I) {i : I} (hi : i ∈ U) (p : ℕ)
    (a b d : Finset I → ℝ) (hb : ∀ A ⊆ U.erase i, a A = b A)
    (hd : ∀ A ⊆ U.erase i, a (insert i A) = d A) (C : ℝ) :
    mass U (p+1) (fun A => |C-a A|) =
      mass (U.erase i) (p+1) (fun A => |C-b A|) + mass (U.erase i) p (fun A => |C-d A|) := by
  have h := mass_insert (U.erase i) (by simp : i ∉ U.erase i) p (fun A => |C-a A|)
  rw [insert_erase hi] at h
  rw [h]
  congr 1
  · exact sum_congr rfl fun A hA => by dsimp; rw [hb A (mem_powersetCard.mp hA).1]
  exact sum_congr rfl fun A hA => by dsimp; rw [hd A (mem_powersetCard.mp hA).1]

theorem slice_tree (U : Finset I) (hn : k ≤ U.card) (hp : k ≤ p) (hq : k ≤ q)
    {o : ℕ} (ho : k ≤ o)
    {a : (V → ℝ) → ℝ} (ha : Reads k a)
    {r : Finset I → V → ℝ} (hr : OneSign r) {C : ℝ} (hC : 0 ≤ C) (u v : ℕ) :
    (overlap U.card p q o k u v : ℝ) * C ≤
      u * mass U p (fun A => |C-a (r A)|) + u * mass U q (fun A => |-C-a (r A)|) +
      v * mass U o (fun A => |0-a (r A)|) := by
  induction k generalizing U p q o a r with
  | zero =>
    rw [Reads] at ha
    have hb (A : Finset I) : a (r A) = a 0 := ha _ _
    simp only [mass,hb,sum_const,card_powersetCard,nsmul_eq_mul,overlap_zero,← mul_assoc,
      ← Nat.cast_mul]
    exact corner_bound _ _ _ hC
  | succ k ih =>
    obtain ⟨i,hi,b,d,hb,hd,h₀,h₁⟩ := split_step ha hr
      (card_pos.mp (by omega : 0 < U.card))
    have hu : U.card = (U.erase i).card+1 := by
      rw [card_erase_of_mem hi]; omega
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    obtain ⟨o,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : o ≠ 0)
    have mstep := fun (n : ℕ) => mass_step U hi n (fun A => a (r A))
      (fun A => b (r A)) (fun A => d (r (insert i A))) h₀ h₁
    rw [hu,overlap_step,Nat.cast_add,add_mul,mstep p C,mstep q (-C),mstep o 0]
    have ha' := ih (U.erase i) (by omega) (by omega : k ≤ p+1) (by omega : k ≤ q+1)
      (by omega : k ≤ o+1) hb hr
    have hb' := ih (U.erase i) (by omega) (by omega : k ≤ p) (by omega : k ≤ q)
      (by omega : k ≤ o) hd (hr.fix i)
    linarith only [ha',hb']

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.slice_tree
