import RealCenterCompare

/-! When the free risk is strictly below the threshold, find a rational split strictly inside the target window. The split need not be a feasible product. -/
namespace Kasumi.Condition.RealCenter
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S P : List Band} {I : Box ℚ}
variable {x y z l u r : ℝ} {s t a b : ℚ} {i j : Bool} {d : Ordering}


def testCut (L : System n) (S : List Band) (I : Box ℚ) (t : ℚ) (k : ℕ) :=
  bend t (reach L S I true k).2 + 1/(2:ℚ)^k

def succeeds (L : System n) (S : List Band) (I : Box ℚ) (t : ℚ) (k : ℕ) : Bool :=
  decide (bend t (testCut L S I t k)<(reach L S I false k).1)

theorem succeeds_at (hi : 0≤I.1) (ht : 0≤t) (he : Envelope L S I l u) (k : ℕ)
    (hh : succeeds L S I t k=true) :
    bend (t:ℝ) u < testCut L S I t k ∧ bend (t:ℝ) (testCut L S I t k) < l := by
  have hu := nonneg hi he.upper.legal.1
  have h₁ := (reaches he.upper k).legal.1.2
  have h₂ := (reaches he.lower k).legal.1.1
  constructor
  · rw [testCut,Rat.cast_add,bend_cast]
    exact (bend_mono ht hu h₁).trans_lt (lt_add_of_pos_right _ (by positivity))
  refine lt_of_lt_of_le ?_ h₂
  rw [←bend_cast]
  have hd := of_decide_eq_true hh
  exact_mod_cast hd

theorem eventually_cut (hi : 0≤I.1) (ht : 0≤t) (he : Envelope L S I l u)
    (hh : bend (↑(2*t):ℝ) u<l) :
    ∀ᶠ k in atTop, succeeds L S I t k=true := by
  have hu := nonneg hi he.upper.legal.1
  have hl := (restart_track he.lower he.lower hi).focus.to_left
  have hv := (restart_track he.upper he.upper hi).focus.to_right
  have he₁ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_div_atTop 1
  have hs : Tendsto (fun k => (testCut L S I t k:ℝ)) atTop (𝓝 (bend (t:ℝ) u)) := by
    simpa only [testCut,Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,
      bend_cast,add_zero] using (bend_tends ht hu hv).add he₁
  rw [doubled ht hu] at hh
  have hm := (bend_tends ht (lift_bend ht hu) hs).eventually_lt hl hh
  filter_upwards [hm] with k hk
  unfold succeeds
  apply decide_eq_true
  rw [←bend_cast] at hk
  exact_mod_cast hk

theorem divides_record (hi : 0≤I.1) (hs : Possible L S I) (ht : 0≤t)
    (ha : compareEdge L S S I false true (2*t) hi hs hs (by positivity) = .lt) :
    ∃ k, succeeds L S I t (stage 0 k)=true := by
  obtain ⟨l,u,he⟩ := envelope hs
  have hv := edge_answer hi hs hs (show 0≤2*t by positivity) he.lower he.upper
  rw [ha] at hv
  obtain ⟨j,hj⟩ := eventually_atTop.1 (eventually_cut hi ht he hv)
  exact ⟨j,hj _ (Nat.lt_two_pow_self.le.trans (Nat.le_add_left ..))⟩

def divider (L : System n) (S : List Band) (I : Box ℚ) (t : ℚ)
    (hi : 0≤I.1) (hs : Possible L S I) (ht : 0≤t)
    (ha : compareEdge L S S I false true (2*t) hi hs hs (by positivity) = .lt) :=
  testCut L S I t (stage 0 (Nat.find (divides_record hi hs ht ha)))

theorem divide_at (hi : 0≤I.1) (hs : Possible L S I) (ht : 0≤t)
    (ha : compareEdge L S S I false true (2*t) hi hs hs (by positivity) = .lt)
    (he : Envelope L S I l u) :
    let r : ℝ := divider L S I t hi hs ht ha
    bend (t:ℝ) u < r ∧ bend (t:ℝ) r < l :=
  succeeds_at hi ht he _ (Nat.find_spec (divides_record hi hs ht ha))

end Kasumi.Condition.RealCenter
#print axioms Kasumi.Condition.RealCenter.succeeds_at
#print axioms Kasumi.Condition.RealCenter.eventually_cut
#print axioms Kasumi.Condition.RealCenter.divides_record
#print axioms Kasumi.Condition.RealCenter.divide_at
