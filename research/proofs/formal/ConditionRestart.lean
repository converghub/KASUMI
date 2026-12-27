import ConditionGeneralGuarantee

/-! Restart exact comparison from the already computed endpoint brackets. The original barriers remain valid even when a bracket endpoint is an interior point of the initial search interval. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {J K : Box ℚ} {l u : ℝ} {B : ℕ → Box ℚ} {right : Bool}

variable {t : ℚ}

structure Refinement (L : System n) (S : List Band) (I J K : Box ℚ) : Prop where
  possible : Possible L S I
  lower : 0≤J.1
  upper : 0≤K.1
  retains : ∀ l u, Envelope L S I l u → Extreme L S J false l ∧ Extreme L S K true u

theorem restart_track (he : Extreme L S I right x)
    (hh : Extreme L S J right x) (hi : 0≤J.1) :
    Track (barriers L S I) (reach L S J right) x := by
  refine ⟨barrier_clean L S I,extreme_hit he,
    ⟨fun k => (reaches hh k).legal.1,?_⟩,?_⟩
  · intro δ hδ
    have hd := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_div_atTop
      ((br J).2-(br J).1)).eventually_lt_const hδ
    filter_upwards [hd] with k hk
    rw [width,Rat.cast_sub]
    exact (reach_box hh k).width.trans_lt hk
  intro k
  have ht : (0:ℝ)≤(br J).1 := by simpa [br] using hi
  have hu : (0:ℝ)≤(reach L S J right k).1 := ht.trans (reach_box hh k).left
  exact_mod_cast hu

theorem restart_ready (h : Refinement L S I J K) (ht : 0≤t) :
    ReadyToCompare t (barriers L S I) (barriers L S I)
      (reach L S J false) (reach L S K true) := by
  obtain ⟨l,u,he⟩ := envelope h.possible
  obtain ⟨hl,hu⟩ := h.retains l u he
  exact ⟨ht,l,u,restart_track he.lower hl h.lower,restart_track he.upper hu h.upper⟩

def resumeGap (L : System n) (S : List Band) (I J K : Box ℚ) (t : ℚ)
    (h : Refinement L S I J K) (ht : 0≤t) : Decision :=
  match quick t J K with
  | some d => ⟨d,0⟩
  | none =>
    let P := barriers L S I
    compareBoxes t P P (reach L S J false) (reach L S K true) 0 (restart_ready h ht)

theorem resumed (h : Refinement L S I J K) (ht : 0≤t) (he : Envelope L S I l u) :
    Says (bend (t:ℝ) u) l (resumeGap L S I J K t h ht).outcome := by
  obtain ⟨hl,hu⟩ := h.retains l u he
  rw [resumeGap]
  split
  · exact quick_sound ht h.upper hl.legal.1 hu.legal.1 ‹_›
  exact compareBoxes_sound (restart_track he.lower hl h.lower)
    (restart_track he.upper hu h.upper) 0 (restart_ready h ht)

end Kasumi.Condition
#print axioms Kasumi.Condition.restart_track
#print axioms Kasumi.Condition.restart_ready
#print axioms Kasumi.Condition.resumed
