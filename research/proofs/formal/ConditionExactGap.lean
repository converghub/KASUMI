import ConditionComparison

/-! Exact comparison of a reciprocal gap with a rational level. The fast path does not construct any Schur polynomial when the first two boxes already separate. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {l u : ℝ} {p : Pol} {ps qs : List Pol} {B : ℕ → Box ℚ}
variable {t a b : ℚ} {J : Box ℚ} {C : ℕ → Box ℚ}
variable {d : Ordering}

structure GapInput (L : System n) (S : List Band) (I : Box ℚ) : Prop where
  right : RightWay L S
  feasible : Possible L S I
  nonnegative : 0≤I.1

theorem gap_ready (h : GapInput L S I) (ht : 0≤t) :
    ReadyToCompare t (barriers L S I) (barriers L S I)
      (trackBox L S I false) (trackBox L S I true) := by
  obtain ⟨l,u,he⟩ := ends h.right h.feasible
  exact ⟨ht,l,u,tracking h.right he h.nonnegative false,tracking h.right he h.nonnegative true⟩

def gap (L : System n) (S : List Band) (I : Box ℚ) (t : ℚ) (s : ℕ)
    (h : GapInput L S I) (ht : 0≤t) : Decision :=
  let B := trackBox L S I false
  let C := trackBox L S I true
  match quick t (B s) (C s) with
  | some d => ⟨d,s⟩
  | none =>
    let P := barriers L S I
    compareBoxes t P P B C s (gap_ready h ht)

theorem gap_sound (h : GapInput L S I) (ht : 0≤t) (he : Ends L S I l u) (s : ℕ) :
    Says (bend (t:ℝ) u) l (gap L S I t s h ht).outcome := by
  have hl : Track (barriers L S I) (trackBox L S I false) l := tracking h.right he h.nonnegative false
  have hu : Track (barriers L S I) (trackBox L S I true) u := tracking h.right he h.nonnegative true
  rw [gap]
  split
  · exact quick_sound ht (hu.nonneg s) (hl.focus.covers s) (hu.focus.covers s) ‹_›
  exact compareBoxes_sound hl hu s (gap_ready h ht)

theorem says_scaled {a b v : ℝ} (hv : 0<v) (h : x-y=(a-b)*v) :
    Says a b d ↔ Says x y d := by
  cases d <;> simp only [Says]
  · rw [←sub_neg,←sub_neg (a:=x),h]
    simp [mul_neg_iff,hv,not_lt.mpr hv.le]
  · rw [←sub_eq_zero,←sub_eq_zero (a:=x),h,mul_eq_zero,or_iff_left hv.ne']
  rw [←sub_pos,←sub_pos (a:=x),h]
  simp [mul_pos_iff,hv,not_lt.mpr hv.le]

theorem says_gap {e r : ℝ} (he : 0<e) (hr : 0≤r) (hl : 0<l) (hu : 0<u) :
    Says (bend (2*r/e) u) l d ↔ Says ((e/l-e/u)/2) r d := by
  have hz : 0<bend (2*r/e) u := by unfold bend; positivity
  refine says_scaled (v:=e/(2*l*bend (2*r/e) u)) (by positivity) ?_
  have hd : 0<1+2*r/e*u := by positivity
  unfold bend
  field_simp
  ring

end Kasumi.Condition
#print axioms Kasumi.Condition.gap_ready
#print axioms Kasumi.Condition.gap_sound
#print axioms Kasumi.Condition.says_scaled
#print axioms Kasumi.Condition.says_gap
