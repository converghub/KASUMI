import SparsePeel

/-! A sparse set of k monomials plus one alternating profile cannot vanish at k+1 distinct positive pressures. -/
noncomputable section
namespace Kasumi.Buried.Moment.Sparse
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

variable {F G H J : ℝ → ℝ} {U : Finset ℝ} {R₀ R₁ : Finset ℕ} {c b₀ : ℕ → ℝ}

variable {I : Finset ℕ} {v : ℝ}

variable {o : ℝ}

theorem independent (ho : o≤a.lo) (hf : alternating a I.card F) (hn : ∀ i∈I, n ≤ i)
  (hc : I.card<U.card)
  (hh : ∀ x∈U, x∈Ioo a.lo a.hi ∧ mix o I c n F v x=0) :
  v=0 ∧ ∀ i∈I, c i=0 := by
  induction I using Finset.strongInductionOn generalizing n U F c v
  rename_i I ih
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
  rcases I.eq_empty_or_nonempty with h|h
  · subst I
    have ht : v*F x=0 := by simpa only [mix,Finset.sum_empty,zero_add] using (hh x hx).2
    exact ⟨(mul_eq_zero.mp ht).resolve_right (positive hf (hh x hx).1).ne',by simp⟩
  let m := I.min' h
  have hm : m∈I := Finset.min'_mem _ _
  have hlo : ∀ i∈I, m ≤ i := fun i hi => Finset.min'_le _ _ hi
  have hn' : ∀ i∈I.erase m, m+1 ≤ i := by
    intro i hi
    obtain ⟨hne,hi'⟩ := Finset.mem_erase.mp hi
    exact Nat.succ_le_of_lt (lt_of_le_of_ne (hlo i hi') (Ne.symm hne))
  have hsize : I.card=(I.erase m).card+1 := (Finset.card_erase_add_one hm).symm
  have h₁ := divide ho hf (m-n)
  rw [hsize] at h₁
  obtain ⟨_,g,hg,dg⟩ := h₁
  have hz (p : ℝ) (hp : p∈U) :
      p∈Ioo a.lo a.hi ∧ mix o I c m (fun z => F z/(z-o)^(m-n)) v p=0 :=
    ⟨(hh _ hp).1,by rw [peel hlo (hn m hm) (pos ho (hh p hp).1),(hh p hp).2,zero_div]⟩
  obtain ⟨V,hv,hu⟩ := rolled
    (fun p hp => lower (o:=o) (c:=c) (v:=v) m hm p (dg p hp)) hz
  obtain ⟨he,ht⟩ := ih (I.erase m) (Finset.erase_ssubset hm) hg hn' (by omega) hu
  have he' : v=0 := neg_eq_zero.mp he
  have h₀ (i) (hi : i∈I.erase m) : c i=0 :=
    (mul_eq_zero.mp (ht i hi)).resolve_right (by
      exact_mod_cast (Nat.sub_pos_of_lt (hn' i hi)).ne')
  refine ⟨he',fun i hi => ?_⟩
  by_cases h' : i=m
  · subst i
    have H := (hh x hx).2
    rw [mix,he',zero_mul,add_zero,←Finset.add_sum_erase _ _ hm,
      Finset.sum_eq_zero (fun j hj => by rw [h₀ j hj,zero_mul]),add_zero] at H
    exact (mul_eq_zero.mp H).resolve_right (pow_ne_zero _ (pos ho (hh _ hx).1).ne')
  exact h₀ i (Finset.mem_erase.mpr ⟨h',hi⟩)

end Kasumi.Buried.Moment.Sparse
#print axioms Kasumi.Buried.Moment.Sparse.independent
