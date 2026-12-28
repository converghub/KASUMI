import DeepFloorRoll

noncomputable section
namespace Kasumi.Grid.Deep.Spread
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Extra.Multi
open OrderLaw.Oracle (Reads)
variable {I V : Type} [DecidableEq I] {p q k m : ℕ} {u : ℝ}



theorem weighted_tree {ρ : ℝ} (U : Finset I) (f : I → ℝ) (b : ℝ) (s : Book) (t : ℕ → ℕ)
    (hn : 1000+k ≤ U.card) (hq : k ≤ q)
    {a : (V → ℝ) → ℝ} (ha : Reads k a)
    {r : Finset I → V → ℝ} (hr : OneSign r) (hu : 0 ≤ u) (h : Remains U f k u)
    (hb : Robust U f k ρ) :
    u*posterior U.card q k s t + ρ*total U.card q k s t ≤
      Multi.total (weigh f b q U (fun A => a (r A))) s := by
  induction k generalizing q U a r t b with
  | zero =>
    rw [Reads] at ha
    rw [posterior_zero,total_zero]
    let v := (∑ i ∈ U, f i) / U.card
    have hn' : (0:ℝ) < U.card := by exact_mod_cast (show 0 < U.card by omega)
    have hv : u ≤ v := (le_div_iff₀ hn').mpr (h U (by rfl) (by simp))
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)) _) ?_
    exact credit_extra q (t 0) b (a 0) _ (fun A => ha _ _) (div_mul_cancel₀ _ hn'.ne').symm
      (by omega) (hb U (by rfl) (by simp) v) (hu.trans hv) s
  | succ k ih =>
    obtain ⟨i,hi,g,d,hg,hd,h₀,h₁⟩ := split_step ha hr (card_pos.mp (by omega : 0 < U.card))
    have hn' : U.card = (U.erase i).card+1 := by rw [card_erase_of_mem hi]; omega
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    rw [hn',posterior_step,total_step,Nat.cast_add,Nat.cast_add,mul_add,mul_add,add_add_add_comm,
      branch U f q b s hi (fun A => a (r A)) (fun A => g (r A))
        (fun A => d (r (insert i A))) h₀ h₁]
    have hh := Deep.next U f h hi
    have hrb := propagate hb hi
    exact add_le_add (ih _ _ _ (by omega) (by omega) hg hr hh hrb)
      (ih _ _ _ (by omega) (by omega) hd (hr.fix i) hh hrb)


end Kasumi.Grid.Deep.Spread
#print axioms Kasumi.Grid.Deep.Spread.weighted_tree
