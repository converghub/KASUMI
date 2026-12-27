import ConditionProbe

/-! A terminating exact comparison on rational bisection sequences. No lower bound on the separation of unequal algebraic numbers is needed. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {l u : ℝ} {p : Pol} {ps qs : List Pol} {B : ℕ → Box ℚ}
variable {t a b : ℚ} {J : Box ℚ} {C : ℕ → Box ℚ}
variable {d : Ordering}

structure Decision where
  outcome : Ordering
  depth : ℕ
  deriving Repr

structure Track (ps : List Pol) (B : ℕ → Box ℚ) (z : ℝ) : Prop where
  clean : Clean ps
  hit : Hit ps z
  focus : Focus B z
  nonneg : ∀ k, 0≤(B k).1

def ReadyToCompare (t : ℚ) (ps qs : List Pol) (B C : ℕ → Box ℚ) :=
  0≤t ∧ ∃ l u, Track ps B l ∧ Track qs C u

def testContact (t : ℚ) (ps qs : List Pol) (B C : ℕ → Box ℚ) (s j : ℕ) :=
  probe t ps qs (B (stage s j)) (C (stage s j))

theorem contact_found (h : ReadyToCompare t ps qs B C) (s : ℕ) :
    ∃ j, (testContact t ps qs B C s j).isSome=true := by
  obtain ⟨ht,l,u,hl,hu⟩ := h
  have hu₀ : (0:ℝ)≤u :=
    (show (0:ℝ)≤(C 0).1 by exact_mod_cast hu.nonneg 0).trans (hu.focus.covers 0).1
  have hJ : ∀ i, i≤stage s i := fun _ => Nat.lt_two_pow_self.le.trans (Nat.le_add_left ..)
  exact (probe_stable ht hu₀ hl.clean hu.clean
    (hl.focus.select _ hJ) (hu.focus.select _ hJ)).exists

def compareBoxes (t : ℚ) (ps qs : List Pol) (B C : ℕ → Box ℚ) (s : ℕ)
    (h : ReadyToCompare t ps qs B C) : Decision :=
  let j := Nat.find (contact_found h s)
  ⟨(testContact t ps qs B C s j).getD .eq,stage s j⟩

theorem compareBoxes_sound (hl : Track ps B l) (hu : Track qs C u) (s : ℕ)
    (h : ReadyToCompare t ps qs B C) :
    Says (bend (t:ℝ) u) l (compareBoxes t ps qs B C s h).outcome := by
  let j := Nat.find (contact_found h s)
  have hj : (testContact t ps qs B C s j).isSome=true := Nat.find_spec (contact_found h s)
  change Says _ _ ((testContact t ps qs B C s j).getD .eq)
  cases he : testContact t ps qs B C s j with
  | none => rw [he] at hj; contradiction
  | some d =>
    exact probe_sound h.1 (hu.nonneg (stage s j)) (hl.focus.covers (stage s j))
      (hu.focus.covers _) hl.hit hu.hit he

def trackBox (L : System n) (S : List Band) (I : Box ℚ) (right : Bool) (k : ℕ) :=
  bisect (route L S) right k I

theorem tracking (hw : RightWay L S) (he : Ends L S I l u) (hi : 0≤I.1) (right : Bool) :
    Track (barriers L S I) (trackBox L S I right) (if right then u else l) := by
  have hh := fun k => bracket hw he k right
  refine ⟨barrier_clean L S I,?_,⟨fun k => ⟨(hh k).lower,(hh k).upper⟩,?_⟩,?_⟩
  · split
    · exact (endpoints he).2
    exact (endpoints he).1
  · intro δ hδ
    have hd := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_div_atTop
      ((br I).2-(br I).1)).eventually_lt_const hδ
    filter_upwards [hd] with k hk
    rw [width,Rat.cast_sub]
    exact (hh k).width.trans_lt hk
  intro k
  have ht : (0:ℝ)≤(br I).1 := by simpa [br] using hi
  have hu : (0:ℝ)≤(trackBox L S I right k).1 := ht.trans (hh k).left
  exact_mod_cast hu

end Kasumi.Condition
#print axioms Kasumi.Condition.contact_found
#print axioms Kasumi.Condition.compareBoxes_sound
#print axioms Kasumi.Condition.tracking
