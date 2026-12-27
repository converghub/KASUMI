import ConditionBlocks

/-! Two exact linear passes using opposing half-bands. Each comparison makes at most one directed feasibility query. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {J K : Box ℚ} {l u : ℝ} {B : ℕ → Box ℚ} {right : Bool}

variable {f g b : Band} {d : Ordering}

variable {p : Pol}

variable {ι : Type} {F : ι → Band} {u v : ι} {us : List ι}

theorem blocks_refl (L : System n) (I : Box ℚ) (r : Bool) (f : Band) :
    Blocks L I r f f := fun _ _ _ h => h

theorem blocks_trans (h₁ : Blocks L I right f g) (h₂ : Blocks L I right g b) :
    Blocks L I right f b := fun x hx he h => h₂ x hx he (h₁ x hx he h)

def bestOne (L : System n) (I : Box ℚ) (F : ι → Band) (right : Bool) (u v : ι) :=
  if firstWins L I right (F u) (F v) then u else v

def sweepSide (L : System n) (I : Box ℚ) (F : ι → Band) (right : Bool) (u : ι) (us : List ι) :=
  us.foldl (bestOne L I F right) u

theorem bestOne_blocks (L : System n) (I : Box ℚ) (F : ι → Band) (right : Bool) (u v : ι)
    (h₁ : AntitoneOn (E (F u).p) {x | Fits L x}) (h₂ : AntitoneOn (E (F v).p) {x | Fits L x}) :
    let w := bestOne L I F right u v
    Blocks L I right (F w) (F u) ∧ Blocks L I right (F w) (F v) := by
  intro w
  have h := winner (I:=I) (right:=right) h₁ h₂
  unfold w bestOne
  split
  · rename_i hv
    rw [if_pos hv] at h
    exact ⟨blocks_refl _ _ _ _,h⟩
  rename_i hv
  rw [if_neg hv] at h
  exact ⟨h,blocks_refl _ _ _ _⟩

theorem sweeps (I : Box ℚ) (right : Bool) (hw : RightWay L ((u::us).map F)) :
    let w := sweepSide L I F right u us
    w∈u::us ∧ ∀ v∈u::us, Blocks L I right (F w) (F v) := by
  induction us generalizing u with
  | nil => exact ⟨List.mem_cons_self,List.forall_mem_cons.mpr ⟨blocks_refl _ _ _ _,by simp⟩⟩
  | cons v us ih =>
    let a := bestOne L I F right u v
    have ha : a∈u::v::us := by unfold a bestOne; split <;> simp
    have hw' : RightWay L ((a::us).map F) := by
      intro b hb
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
      apply hw
      apply List.mem_map_of_mem
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ha
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)
    obtain ⟨hm,hh⟩ := ih hw'
    have h₀ := hh a List.mem_cons_self
    obtain ⟨h₁,h₂⟩ := bestOne_blocks L I F right u v (hw _ (by simp)) (hw _ (by simp))
    constructor
    · rcases List.mem_cons.mp hm with h|h
      · exact h.symm ▸ ha
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    refine List.forall_mem_cons.mpr ⟨blocks_trans h₀ h₁,List.forall_mem_cons.mpr
      ⟨blocks_trans h₀ h₂,?_⟩⟩
    exact fun z hz => hh z (List.mem_cons_of_mem _ hz)

end Kasumi.Condition
#print axioms Kasumi.Condition.blocks_refl
#print axioms Kasumi.Condition.blocks_trans
#print axioms Kasumi.Condition.bestOne_blocks
#print axioms Kasumi.Condition.sweeps
