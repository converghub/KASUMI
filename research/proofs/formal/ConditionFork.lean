import ConditionTree

/-! The matrix feasibility test may discard a whole half even when the extra observations have disconnected sublevel sets. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {J K : Box ℚ} {l u : ℝ} {B : ℕ → Box ℚ} {right : Bool}

theorem parts_cover (hi : I.1≤I.2) :
    Possible L S I ↔ Possible L S (part I false) ∨ Possible L S (part I true) := by
  have h₀ : (I.1:ℝ)≤↑(mid I) := by exact_mod_cast (divides hi false).2.1
  have h₁ : (↑(mid I):ℝ)≤I.2 := by exact_mod_cast (divides hi true).2.1
  constructor
  · rintro ⟨x,hx,hs⟩
    rcases le_total x (↑(mid I):ℝ) with h|h
    · exact Or.inl ⟨x,⟨hx.1,h⟩,hs⟩
    exact Or.inr ⟨x,⟨h,hx.2⟩,hs⟩
  rintro (⟨x,hx,hs⟩|⟨x,hx,hs⟩)
  · exact ⟨x,⟨hx.1,hx.2.trans h₁⟩,hs⟩
  exact ⟨x,⟨h₀.trans hx.1,hx.2⟩,hs⟩

theorem skip_lower (hp : Possible L S (part I false)) : route L [] (mid I)≠.lt := by
  rintro h
  obtain ⟨x,hx,hm,_⟩ := hp
  have hs := routed (show RightWay L [] by simp [RightWay]) (mid I)
  rw [h] at hs
  exact not_le.mpr (hs x ⟨hm,by simp⟩) hx.2

theorem skip_upper (hp : Possible L S (part I true)) : route L [] (mid I)≠.gt := by
  rintro h
  obtain ⟨x,hx,hm,_⟩ := hp
  have hs := routed (show RightWay L [] by simp [RightWay]) (mid I)
  rw [h] at hs
  exact not_le.mpr (hs x ⟨hm,by simp⟩) hx.1

structure Work (L : System n) (S : List Band) where
  box : Box ℚ

instance : WellFoundedRelation (Work L S) where
  rel := InvImage (Child L S) Work.box
  wf := InvImage.wf _ (child_wf L S)

theorem descends (hi : I.1≤I.2) (hh : inspect L S I=none) (b : Bool) :
    WellFoundedRelation.rel (⟨part I b⟩ : Work L S) ⟨I⟩ :=
  ⟨hi,hh,b,rfl⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.parts_cover
#print axioms Kasumi.Condition.skip_lower
#print axioms Kasumi.Condition.skip_upper
#print axioms Kasumi.Condition.descends
