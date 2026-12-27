import ConditionRank

/-! A single fold needs one exact endpoint comparison per added reading. The winner belongs to the original list and dominates the complete list on its side. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {J K : Box ℚ} {l u : ℝ} {B : ℕ → Box ℚ} {right : Bool}

variable {f g b : Band} {d : Ordering}

theorem elect_rank (hf : Extreme L [f] I right x) (hg : Extreme L [g] I right y)
    (he : Says y x d) :
    if elect right d then Dominates L I right f g else Dominates L I right g f := by
  have hh := elect_valid (right:=right) he
  split
  · rename_i hi
    rw [if_pos hi] at hh
    exact endpoint_rank hf hg hh
  rename_i hi
  rw [if_neg hi] at hh
  exact endpoint_rank hg hf hh

theorem wins_by_default (h : anyPoint L [f] I≠true) : Dominates L I right f g := by
  intro x hx
  exact (h ((any_point ..).mpr ⟨x,hx⟩)).elim

theorem duel_valid (hi : 0≤I.1) (L : System n) (right : Bool) (f g : Band) :
    if duel L I hi right f g then Dominates L I right f g else Dominates L I right g f := by
  rw [duel]
  split
  · rename_i hf
    split
    · rename_i hg
      obtain ⟨x,hx⟩ := face right ((any_point ..).mp hf)
      obtain ⟨y,hy⟩ := face right ((any_point ..).mp hg)
      have hh := compareBoxes_sound (restart_track hx hx hi) (restart_track hy hy hi) 0
        (rank_ready hi right ((any_point ..).mp hf) ((any_point ..).mp hg))
      rw [Rat.cast_zero,bend,zero_mul,add_zero,div_one] at hh
      exact elect_rank hx hy hh
    exact wins_by_default ‹_›
  exact wins_by_default ‹_›

variable {ι : Type} (L : System n) (I : Box ℚ) (hi : 0≤I.1) (F : ι → Band) (right : Bool)

def pickOne (u v : ι) :=
  if duel L I hi right (F u) (F v) then u else v

theorem dominates_both (u v : ι) :
    let w := pickOne L I hi F right u v
    Dominates L I right (F w) (F u) ∧ Dominates L I right (F w) (F v) := by
  have h := duel_valid hi L right (F u) (F v)
  intro w
  unfold w pickOne
  split
  · rename_i hh
    rw [if_pos hh] at h
    exact ⟨rank_refl L I right _,h⟩
  rename_i hh
  rw [if_neg hh] at h
  exact ⟨h,rank_refl L I right _⟩

def reduceList (u : ι) (us : List ι) := us.foldl (pickOne L I hi F right) u

theorem reduce_list (u : ι) (us : List ι) :
    let w := reduceList L I hi F right u us
    w∈u::us ∧ ∀ v∈u::us, Dominates L I right (F w) (F v) := by
  induction us generalizing u with
  | nil => exact ⟨List.mem_cons_self,List.forall_mem_cons.mpr
      ⟨rank_refl L I right (F u),by simp⟩⟩
  | cons v us ih =>
    let a := pickOne L I hi F right u v
    obtain ⟨hw,hm⟩ := ih a
    have h₀ := hm a List.mem_cons_self
    obtain ⟨h₁,h₂⟩ := dominates_both L I hi F right u v
    constructor
    · rcases List.mem_cons.mp hw with h|h
      · have ha : a∈u::v::us := by unfold a pickOne;split <;> simp
        exact h.symm ▸ ha
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    refine List.forall_mem_cons.mpr ⟨rank_trans h₀ h₁,List.forall_mem_cons.mpr
      ⟨rank_trans h₀ h₂,?_⟩⟩
    exact fun z hz => hm z (List.mem_cons_of_mem _ hz)

end Kasumi.Condition
#print axioms Kasumi.Condition.elect_rank
#print axioms Kasumi.Condition.wins_by_default
#print axioms Kasumi.Condition.duel_valid
#print axioms Kasumi.Condition.dominates_both
#print axioms Kasumi.Condition.reduce_list
