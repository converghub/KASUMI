import DeepFloorDrift

noncomputable section
namespace Kasumi.Grid.Deep.Spread
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
variable {I : Type} [DecidableEq I] {U : Finset I} {p : ℕ} {f : I → ℝ}


def balanced (n p : ℕ) := 47*n ≤ 100*p ∧ 100*p ≤ 53*n
instance (n p : ℕ) : Decidable (balanced n p) := by unfold balanced; infer_instance

def moment (U : Finset I) (p : ℕ) (f : I → ℝ) (k : ℕ) :=
  mass U p (fun A => (amount f A)^k)

omit [DecidableEq I] in
theorem power_pos (f : I → ℝ) (A : Finset I) : 0 ≤ power f A :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem bounds (hf : amount f U = 0) (hp : balanced U.card p) {A : Finset I}
    (hA : A ∈ powersetCard p U) :
    47/100*U.card * power f U ≤ crossPower f U A ∧
    crossPower f U A ≤ 53/100*U.card * power f U + 2*(amount f A)^2 := by
  obtain ⟨ha,rfl⟩ := mem_powersetCard.mp hA
  have hd := card_sdiff_add_card_eq_card ha
  unfold balanced at hp
  have ha1 : (47:ℝ)*U.card ≤ 100*A.card := by exact_mod_cast hp.1
  have ha2 : (100:ℝ)*A.card ≤ 53*U.card := by exact_mod_cast hp.2
  have hb1 : (47:ℝ)*U.card ≤ 100*(U \ A).card := by
    exact_mod_cast (show 47*U.card ≤ 100*(U \ A).card by omega)
  have hb2 : (100:ℝ)*(U \ A).card ≤ 53*U.card := by
    exact_mod_cast (show 100*(U \ A).card ≤ 53*U.card by omega)
  have hs : power f (U \ A)+power f A = power f U := sum_sdiff ha
  rw [power_split hf ha,← hs]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right ha1 (power_pos f (U \ A)),
      mul_le_mul_of_nonneg_right hb1 (power_pos f A),sq_nonneg (amount f A)]
  linarith only [mul_le_mul_of_nonneg_right ha2 (power_pos f (U \ A)),
    mul_le_mul_of_nonneg_right hb2 (power_pos f A)]

theorem variance (hf : amount f U = 0) (hn : 0 < U.card) (hp : balanced U.card p) :
    47/200 * power f U * U.card.choose p ≤ moment U p f 2 := by
  have he := exchange hf p (fun x => x)
  have hh : (∑ w ∈ moves U p, step f w * (amount f w.1-amount f (back w).1)) =
      mass U p (crossPower f U) := by
    rw [sum_congr rfl (g:=fun w => (step f w)^2)
      (fun w hw => by rw [(revert_move (f:=f) hw).2.2,sub_sub_cancel,step,← sq]; rfl)]
    exact count_moves U p _
  simp only [hh,← sq] at he
  have hl := sum_le_sum (s:=powersetCard p U) fun _ hA => (bounds hf hp hA).1
  rw [sum_const,nsmul_eq_mul,card_powersetCard] at hl
  unfold moment mass at *
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < U.card)
  linarith only [he,hl]

end Kasumi.Grid.Deep.Spread
#print axioms Kasumi.Grid.Deep.Spread.bounds
#print axioms Kasumi.Grid.Deep.Spread.variance
