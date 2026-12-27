import BuriedWeakProtocol

/-! A dyadic grid with both endpoints keeps strictly more than 2^d candidates after any n − d local answers on a suitable adversarial branch. The sections need not be intervals. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
variable {n q : ℕ} {S : Finset (PackingIndex n)}

def Rich (q : ℕ) (S : Finset (PackingIndex n)) :=
  S.Nonempty ∧ ∀ d : ℕ, d+q ≤ n → 2^d < S.card

theorem full_grid (n : ℕ) : Rich 0 (Finset.univ : Finset (PackingIndex n)) := by
  refine ⟨Finset.univ_nonempty,?_⟩
  intro d hd
  simp only [PackingIndex,Finset.card_univ,Fintype.card_fin]
  exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by norm_num) hd)

theorem still_rich (h : Rich q S) (test : PackingIndex n → Bool) :
    ∃ b, Rich (q+1) (S.filter fun k => test k = b) := by
  have hcard : (S.filter fun k => test k=true).card +
      (S.filter fun k => test k=false).card = S.card := by
    simpa using Finset.filter_card_add_filter_neg_card_eq_card (s:=S) (fun k => test k=true)
  have hh : ∃ b : Bool, S.card ≤ 2*(S.filter fun k => test k = b).card := by
    by_cases hb : S.card ≤ 2*(S.filter fun k => test k=true).card
    · exact ⟨true,hb⟩
    exact ⟨false,by omega⟩
  obtain ⟨b,hb⟩ := hh
  refine ⟨b,Finset.card_pos.mp ?_,?_⟩
  · have hpos := Finset.card_pos.mpr h.1
    omega
  intro d hd
  have he := h.2 (d+1) (by omega)
  rw [pow_succ] at he
  omega

theorem rich_span (h : Rich q S) :
    ∃ l u : PackingIndex n, l ∈ S ∧ u ∈ S ∧ l.val+n+1 ≤ u.val+q := by
  let l := S.min' h.1
  let u := S.max' h.1
  refine ⟨l,u,Finset.min'_mem _ _,Finset.max'_mem _ _,?_⟩
  have he : S ⊆ Finset.Icc l u := fun x hx =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hx,Finset.le_max' _ _ hx⟩
  have hw := Finset.card_le_card he
  rw [Fin.card_Icc] at hw
  have hp := Finset.card_pos.mpr h.1
  by_cases hq : q ≤ n
  · have hd := h.2 (n-q) (by omega)
    have hr : n-q < 2^(n-q) := Nat.lt_two_pow_self
    omega
  omega

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.full_grid
#print axioms Kasumi.BuriedWeak.still_rich
#print axioms Kasumi.BuriedWeak.rich_span
