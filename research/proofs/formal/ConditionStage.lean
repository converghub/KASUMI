import ConditionRoute
import ConditionWalls

/-! The matrix pivot and observation equalities use one common-root decision over the same real parameter. -/
namespace Kasumi.Condition
open Cut Fiber Filter

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {B : ℕ → Box ℚ} {r : Bool}

def Possible (L : System n) (S : List Band) (I : Box ℚ) := ∃ x ∈ interval I, Allow L S x
def positiveTest (L : System n) (S : List Band) (I : Box ℚ) :=
  meet I (constraints L I ++ fringe I (walls S))
def negativeTest (L : System n) (S : List Band) (I : Box ℚ) :=
  forbid (walls S) I || reject L I
def inspect (L : System n) (S : List Band) (I : Box ℚ) :=
  if negativeTest L S I then some false else if positiveTest L S I then some true else none

theorem positive_sound (hi : I.1≤I.2) (he : positiveTest L S I=true) : Possible L S I := by
  obtain ⟨c,hc,hh⟩ := meet_sound hi (ps:=constraints L I ++ fringe I (walls S)) he
  obtain ⟨hl,hs⟩ := (append_zeros ..).mp hh
  exact ⟨c,hc,consistent _ hc hl,(wall_iff ..).mp (supports_bands hc hs)⟩

theorem negative_sound (he : negativeTest L S I=true) : ¬Possible L S I := by
  rintro ⟨c,hc,hl,hs⟩
  rcases Bool.or_eq_true_iff.mp he with h|h
  · exact excludes h hc ((wall_iff ..).mpr hs)
  exact reject_sound L h ⟨c,hc,hl⟩

theorem inspected (hi : I.1≤I.2) (he : inspect L S I=some r) :
    r=true ↔ Possible L S I := by
  unfold inspect at he
  split_ifs at he with hn hp
  · cases he
    exact iff_of_false (by decide) (negative_sound hn)
  · cases he
    exact iff_of_true rfl (positive_sound hi hp)

theorem accepts (hf : Focus B z) (hy : Allow L S z) :
    ∀ᶠ k in atTop, positiveTest L S (B k)=true := by
  obtain ⟨ps,hh,hk⟩ := stable L hf hy.1
  obtain ⟨qs,he,hu⟩ := fringe_final hf ((wall_iff ..).mpr hy.2)
  filter_upwards [hk,hu,meet_finds hf ((append_zeros ..).mpr ⟨hh,he⟩)] with k ht hs hv
  rw [positiveTest,ht,hs]
  exact hv

theorem refuses (hf : Focus B z) (hy : ¬Allow L S z) :
    ∀ᶠ k in atTop, negativeTest L S (B k)=true := by
  by_cases ht : Fits L z
  · have hn := fun hv : Pos (walls S) z => hy ⟨ht,(wall_iff ..).mp hv⟩
    filter_upwards [rejects hf hn] with k hk
    exact Bool.or_eq_true_iff.mpr (.inl hk)
  filter_upwards [reject_finds L hf ht] with k hk
  exact Bool.or_eq_true_iff.mpr (.inr hk)

theorem success (L : System n) (S : List Band) (hf : Focus B z) :
    ∀ᶠ k in atTop, (inspect L S (B k)).isSome=true := by
  by_cases hy : Allow L S z
  · filter_upwards [accepts hf hy] with k hk
    rw [inspect,if_pos hk]
    split <;> rfl
  filter_upwards [refuses hf hy] with k hk
  rw [inspect,if_pos hk]
  rfl

end Kasumi.Condition
#print axioms Kasumi.Condition.positive_sound
#print axioms Kasumi.Condition.negative_sound
#print axioms Kasumi.Condition.inspected
#print axioms Kasumi.Condition.accepts
#print axioms Kasumi.Condition.refuses
#print axioms Kasumi.Condition.success
