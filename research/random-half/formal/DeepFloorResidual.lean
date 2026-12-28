import DeepFloorSmallBall

noncomputable section
namespace Kasumi.Grid.Deep.Spread
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
variable {I : Type} [DecidableEq I] {U : Finset I} {p : ℕ} {f : I → ℝ}


theorem centered (hf : amount f U = 0) (hn : 1000 ≤ U.card) (hp : balanced U.card p)
    {b : ℝ} (hb : b^2 ≤ 11/200*power f U) (t : ℝ) :
    U.card.choose p * b ≤ mass U p (fun A => |amount f A - t|) := by
  have hu : ∑ i ∈ U, f i = 0*U.card := by rwa [zero_mul]
  have h0 : mass U p (amount f) = 0 := by
    simpa only [zero_mul,mul_zero] using average U p f 0 hu
  have hi := interpolate (powersetCard p U) (amount f) t h0
  rw [card_powersetCard] at hi
  have ht : U.card.choose p * |t| ≤ mass U p (fun A => |amount f A-t|) := by
    simpa only [zero_mul,zero_sub,abs_neg] using jensen U p f 0 t hu
  exact estimate (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _) (power_pos ..)
    ht hb (variance hf (by omega) hp) (fourth hf hn hp) hi

theorem deviation {v b : ℝ} (hv : ∑ i ∈ U, f i = v*U.card)
    (hn : 1000 ≤ U.card) (hp : balanced U.card p)
    (hb : b^2 ≤ 11/200*power (fun i => f i-v) U) (t : ℝ) :
    U.card.choose p * b ≤ mass U p (fun A => |amount f A-t|) := by
  have he : amount (fun i => f i-v) U = 0 := by
    rw [amount,sum_sub_distrib,hv,sum_const,nsmul_eq_mul,mul_comm,sub_self]
  refine (centered he hn hp hb (t-p*v)).trans_eq ?_
  refine sum_congr rfl fun A hA => ?_
  simp only [amount,sum_sub_distrib,sum_const,nsmul_eq_mul,(mem_powersetCard.mp hA).2]
  ring_nf

def Robust (U : Finset I) (f : I → ℝ) (k : ℕ) (b : ℝ) :=
  ∀ W ⊆ U, W.card+k=U.card → ∀ v, b^2 ≤ 11/200*power (fun i => f i-v) W

theorem propagate {k : ℕ} {b : ℝ} (h : Robust U f (k+1) b) {i : I} (hi : i ∈ U) :
    Robust (U.erase i) f k b := by
  intro W hW hn
  refine h W (hW.trans (erase_subset _ _)) ?_
  rw [card_erase_of_mem hi] at hn
  have ht := card_pos.mpr (show U.Nonempty from ⟨i,hi⟩)
  omega

end Kasumi.Grid.Deep.Spread
#print axioms Kasumi.Grid.Deep.Spread.centered
#print axioms Kasumi.Grid.Deep.Spread.deviation
#print axioms Kasumi.Grid.Deep.Spread.propagate
