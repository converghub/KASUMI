import RealCenterCompare

/-! Testing a possibly irrational center exactly. Pull the polynomial constraints back to the upper endpoint and check whether adding them preserves that endpoint. -/
namespace Kasumi.Condition.RealCenter
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S P : List Band} {I : Box ℚ}
variable {x y z l u r : ℝ} {s t a b : ℚ} {i j : Bool} {d : Ordering}


def lifted (I : Box ℚ) (t : ℚ) (p : Pol) : Band :=
  let a := pull t p
  ⟨a,0,Q (mag a) (bound I)⟩

def extra (I : Box ℚ) (t : ℚ) (S : List Band) :=
  (walls S).map (lifted I t)

theorem lifted_ok (hi : 0≤I.1) (ht : 0≤t) (hx : x∈interval I) (p : Pol) :
    Holds (lifted I t p) x ↔ 0≤E p (bend (t:ℝ) x) := by
  have hp := (abs_le.mp (majorize (pull t p) hx)).2
  have hz := nonneg hi hx
  have hd := pow_pos (show 0<1+(t:ℝ)*x by positivity) p.length
  simp only [Holds,lifted,Rat.cast_zero,Q_cast,Set.mem_Icc]
  rw [and_iff_left hp,pulled ht hz]
  exact (mul_nonneg_iff_of_pos_right hd)

theorem extra_ok (hi : 0≤I.1) (ht : 0≤t) (hx : x∈interval I) :
    Legal L (S++extra I t S) I x ↔ Legal L S I x ∧ ∀ p∈S, Holds p (bend (t:ℝ) x) := by
  have hh : (∀ b∈extra I t S, Holds b x) ↔ ∀ p∈S, Holds p (bend (t:ℝ) x) := by
    rw [extra,List.forall_mem_map,←wall_iff]
    exact forall_congr' fun p => forall_congr' fun _ => lifted_ok hi ht hx p
  simp only [Legal,Allow,List.forall_mem_append,hh,and_assoc]

def touches (L : System n) (S : List Band) (I : Box ℚ) (t : ℚ)
    (hi : 0≤I.1) (hs : Possible L S I) : Bool :=
  let P := S++extra I t S
  if h : anyPoint L P I then
    decide (compareEdge L S P I true true 0 hi hs ((any_point ..).mp h) le_rfl = .eq)
  else false

theorem match_upper (hi : 0≤I.1) (hs : Possible L S I) (ht : 0≤t)
    (hu : Extreme L S I true u) :
    touches L S I t hi hs=true ↔ ∀ p∈S, Holds p (bend (t:ℝ) u) := by
  let P := S++extra I t S
  have he : Legal L P I u ↔ ∀ p∈S, Holds p (bend (t:ℝ) u) :=
    (extra_ok hi ht hu.legal.1).trans (and_iff_right hu.legal)
  rw [←he,touches]
  split
  · next h =>
      obtain ⟨x,hx⟩ := exists_edge ((any_point ..).mp h) true
      have h₁ := edge_answer hi hs ((any_point ..).mp h) (le_refl (0:ℚ)) hu hx
      simp only [Rat.cast_zero,bend,zero_mul,add_zero,div_one] at h₁
      rw [decide_eq_true_eq]
      constructor
      · intro hm
        rw [hm] at h₁
        exact (show x=u from h₁) ▸ hx.legal
      intro hq
      have ha : x≤u := hu.optimal x ((extra_ok hi ht hx.legal.1).mp hx.legal).1
      have hb : u≤x := hx.optimal u hq
      generalize compareEdge _ _ _ _ _ _ _ _ _ _ _ = d at *
      cases d
      · exact False.elim (not_lt.mpr hb h₁)
      · rfl
      exact False.elim (not_lt.mpr ha h₁)
  next h => exact iff_of_false (by decide) (fun hv => h ((any_point ..).mpr ⟨u,hv⟩))

theorem legal_between (he : Envelope L S I l u) (hx : x∈Set.Icc l u) :
    Legal L S I x ↔ ∀ p∈S, Holds p x := by
  have h1 := he.lower.legal
  have h2 := he.upper.legal
  have hd : Fits L x :=
    (convexity (L:=L) (S:=[]) (by simp [RightWay]) ⟨h1.2.1,by simp⟩ ⟨h2.2.1,by simp⟩ hx).1
  exact ⟨fun hh => hh.2.2,fun hh =>
    ⟨⟨h1.1.1.trans hx.1,hx.2.trans h2.1.2⟩,hd,hh⟩⟩

theorem touch_exact (hi : 0≤I.1) (hs : Possible L S I) (ht : 0≤t)
    (he : Envelope L S I l u) (hh : bend (↑(2*t):ℝ) u=l) :
    touches L S I t hi hs=true ↔ Legal L S I (bend (t:ℝ) u) := by
  have hu := nonneg hi he.upper.legal.1
  rw [doubled ht hu] at hh
  have hz : l≤bend (t:ℝ) u := hh.ge.trans (shrink ht (lift_bend ht hu))
  rw [match_upper hi hs ht he.upper,legal_between he ⟨hz,shrink ht hu⟩]

end Kasumi.Condition.RealCenter
#print axioms Kasumi.Condition.RealCenter.lifted_ok
#print axioms Kasumi.Condition.RealCenter.extra_ok
#print axioms Kasumi.Condition.RealCenter.match_upper
#print axioms Kasumi.Condition.RealCenter.legal_between
#print axioms Kasumi.Condition.RealCenter.touch_exact
