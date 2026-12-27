import ConditionRestart

/-! A certified comparison selects the more restrictive of two lower or upper endpoints. Infeasible individual observations always win. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {J K : Box ℚ} {l u : ℝ} {B : ℕ → Box ℚ} {right : Bool}

variable {f g b : Band} {d : Ordering}

def Ahead (right : Bool) (x y : ℝ) := if right then x≤y else y≤x

def Dominates (L : System n) (I : Box ℚ) (right : Bool) (f g : Band) :=
  ∀ x, Legal L [f] I x → ∃ y, Legal L [g] I y ∧ Ahead right x y

theorem ahead_trans (h₁ : Ahead right x y) (h₂ : Ahead right y z) : Ahead right x z := by
  cases right with
  | false => exact le_trans (show z≤y from h₂) (show y≤x from h₁)
  | true => exact le_trans (show x≤y from h₁) (show y≤z from h₂)

theorem rank_refl (L : System n) (I : Box ℚ) (right : Bool) (f : Band) :
    Dominates L I right f f := fun x hx => ⟨x,hx,by simp [Ahead]⟩

theorem rank_trans (h₁ : Dominates L I right f g) (h₂ : Dominates L I right g b) :
    Dominates L I right f b := by
  intro x hx
  obtain ⟨y,hy,hv⟩ := h₁ x hx
  obtain ⟨z,hz,hu⟩ := h₂ y hy
  exact ⟨z,hz,ahead_trans hv hu⟩

theorem endpoint_rank (hf : Extreme L [f] I right x) (hg : Extreme L [g] I right y)
    (ha : Ahead right x y) : Dominates L I right f g :=
  fun z hz => ⟨y,hg.legal,ahead_trans (hf.optimal z hz) ha⟩

theorem face (right : Bool) (hw : Possible L [f] I) : ∃ x, Extreme L [f] I right x := by
  obtain ⟨l,u,he⟩ := envelope hw
  cases right
  · exact ⟨l,he.lower⟩
  exact ⟨u,he.upper⟩

theorem rank_ready (hi : 0≤I.1) (right : Bool)
    (hf : Possible L [f] I) (hg : Possible L [g] I) :
    ReadyToCompare 0 (barriers L [f] I) (barriers L [g] I)
      (reach L [f] I right) (reach L [g] I right) := by
  obtain ⟨x,hx⟩ := face right hf
  obtain ⟨y,hy⟩ := face right hg
  exact ⟨le_rfl,x,y,restart_track hx hx hi,restart_track hy hy hi⟩

def elect (right : Bool) (d : Ordering) :=
  if right then decide (d≠.lt) else decide (d≠.gt)

theorem elect_valid (h : Says y x d) :
    if elect right d then Ahead right x y else Ahead right y x := by
  cases right <;> cases d <;> simp [Says,elect,Ahead] at h ⊢ <;> linarith

def duel (L : System n) (I : Box ℚ) (hi : 0≤I.1) (right : Bool) (f g : Band) : Bool :=
  if hf : anyPoint L [f] I=true then
    if hg : anyPoint L [g] I=true then
      let d := compareBoxes 0 (barriers L [f] I) (barriers L [g] I)
        (reach L [f] I right) (reach L [g] I right) 0
        (rank_ready hi right ((any_point ..).mp hf) ((any_point ..).mp hg))
      elect right d.outcome
    else false
  else true

end Kasumi.Condition
#print axioms Kasumi.Condition.ahead_trans
#print axioms Kasumi.Condition.rank_refl
#print axioms Kasumi.Condition.rank_trans
#print axioms Kasumi.Condition.endpoint_rank
#print axioms Kasumi.Condition.face
#print axioms Kasumi.Condition.rank_ready
#print axioms Kasumi.Condition.elect_valid
