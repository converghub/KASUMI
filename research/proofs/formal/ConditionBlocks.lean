import ConditionCross

/-! Exact endpoint dominance from one feasibility test. The only tie needing special treatment is an identically vanishing wall. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {J K : Box ℚ} {l u : ℝ} {B : ℕ → Box ℚ} {right : Bool}

variable {f g b : Band} {d : Ordering}

variable {p : Pol}

def Blocks (L : System n) (I : Box ℚ) (r : Bool) (f g : Band) :=
  ∀ x∈interval I, Fits L x → 0≤E (sideWall r f) x → 0≤E (sideWall r g) x

theorem from_crossing (hf : AntitoneOn (E f.p) {x | Fits L x})
    (hg : AntitoneOn (E g.p) {x | Fits L x}) (hn : trim (sideWall right g)≠[])
    (h : Crossing L I right f g) : Blocks L I right g f := by
  obtain ⟨x,_,hx,h₁,h₂⟩ := h
  intro y _ hy h₃
  by_contra! h₄
  have ht : leading (trim (sideWall right g)) := by
    cases he : trim (sideWall right g) with
    | nil => exact (hn he).elim
    | cons a q => exact head_ne he
  cases right with
  | false =>
    have hxy : y<x := by
      by_contra! hv
      exact (not_lt_of_ge (h₁.trans (edge_mono (right:=false) hf hy hx hv))) h₄
    refine no_plateau hxy ht ?_
    intro z hz
    have hz' := inner_psd hy hx hz
    rw [trimmed]
    exact le_antisymm ((edge_mono (right:=false) hg hx hz' hz.2.le).trans h₂)
      (h₃.trans (edge_mono (right:=false) hg hz' hy hz.1.le))
  | true =>
    have hxy : x<y := by
      by_contra! hv
      exact (not_lt_of_ge (h₁.trans (edge_mono (right:=true) hf hy hx hv))) h₄
    refine no_plateau hxy ht ?_
    intro z hz
    have hz' := inner_psd hx hy hz
    rw [trimmed]
    exact le_antisymm ((edge_mono (right:=true) hg hx hz' hz.1.le).trans h₂)
      (h₃.trans (edge_mono (right:=true) hg hz' hy hz.2.le))

def firstWins (L : System n) (I : Box ℚ) (r : Bool) (f g : Band) :=
  if trim (sideWall r g)=[] then true else !(cross L I r f g)

theorem winner (hf : AntitoneOn (E f.p) {x | Fits L x})
    (hg : AntitoneOn (E g.p) {x | Fits L x}) :
    if firstWins L I right f g then Blocks L I right f g else Blocks L I right g f := by
  rw [firstWins]
  split
  · rename_i hh
    exact fun x _ _ _ => (zero_trim hh x).ge
  rename_i hh
  by_cases he : cross L I right f g=true
  · rw [he]
    exact from_crossing hf hg hh ((cross_iff hf hg).mp he)
  have hw : ¬Crossing L I right f g := mt (cross_iff hf hg).mpr he
  simp only [Bool.not_eq_true] at he
  rw [he]
  exact fun x hx hv hu => (lt_of_not_ge (fun h => hw ⟨x,hx,hv,hu,h⟩)).le

end Kasumi.Condition
#print axioms Kasumi.Condition.from_crossing
#print axioms Kasumi.Condition.winner
