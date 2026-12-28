import ExtraLowerStride

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]


def band (a b x : ℤ) : List Dir → Prop
  | [] => a ≤ x ∧ x ≤ b
  | d :: L => a ≤ x ∧ x ≤ b ∧ band a b (x+dx d) L

theorem band_mono {a b p q x : ℤ} {L : List Dir} (ha : p ≤ a) (hb : b ≤ q)
    (hL : band a b x L) : band p q x L := by
  induction L generalizing x with
  | nil => exact ⟨ha.trans hL.1,hL.2.trans hb⟩
  | cons d L ih => exact ⟨ha.trans hL.1,hL.2.1.trans hb,ih hL.2.2⟩

private theorem interval (L : List Dir) (x : ℤ) : ∃ a b,
    band a b x L ∧ a ≤ x ∧ x ≤ b ∧ a ≤ x+net dx L ∧ x+net dx L ≤ b ∧
    2*(b-a) ≤ nx L + (net dx L).natAbs := by
  induction L generalizing x with
  | nil =>
    refine ⟨x,x,?_,le_rfl,le_rfl,?_,?_,?_⟩ <;> simp [band,net,nx,countSteps]
  | cons d L ih =>
    obtain ⟨a,b,hL,ha,hb,hc,hd,he⟩ := ih (x+dx d)
    refine ⟨min a x,max b x,⟨min_le_right _ _,le_max_right _ _,
      band_mono (min_le_left _ _) (le_max_left _ _) hL⟩,
      min_le_right _ _,le_max_right _ _,?_,?_,?_⟩
    · rw [net,← add_assoc]
      exact (min_le_left _ _).trans hc
    · rw [net,← add_assoc]
      exact hd.trans (le_max_left _ _)
    rw [net,show nx (d::L) = (dx d).natAbs + nx L from rfl]
    omega

theorem loop_band {L : List Dir} (hx : net dx L = 0) (x : ℤ) :
    ∃ a b, band a b x L ∧ 2*(b-a) ≤ (nx L:ℤ) := by
  obtain ⟨a,b,hL,_,_,_,_,he⟩ := interval L x
  exact ⟨a,b,hL,by simpa [hx] using he⟩

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.loop_band
