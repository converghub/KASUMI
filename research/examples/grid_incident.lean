import grid_incident_projection

/-! Packed gas-cell sums for the time-continuous sweep and the midpoint readout. -/
noncomputable section

namespace Kasumi.Grid.Incident

/-- A checked decoder for the signed input numerators used by the
replay. No conditions are imposed on the initial front coordinate. -/
def units? (n T R B : ℤ) (D : ℕ) : Option Units :=
  if h : 0 < n ∧ 0 < T ∧ 0 < R ∧ 0 < B ∧ 0 < D then
    some ⟨n,T,R,B,D,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  else none

def column? (g : Units) (i x0 s q : ℤ) : Option (Column g) :=
  if h : 0 < s ∧ g.R < q then some ⟨i,x0,s,q,h.1,h.2⟩ else none

namespace Series
variable {g : Units} {J : Type} [Fintype J] (v : J → Column g)

def bundle : Batch J := ⟨fun j => (v j).ray,g.D,g.doses⟩

def lowerNum (k : ℤ) := ∑ j, (v j).exposed k * (v j).dose
def slackNum (k : ℤ) := ∑ j, (v j).exposed k

def midpointNum (N : ℕ) :=
  ∑ k ∈ Finset.range N, ∑ j, (v j).sample k

def midpointSlack (N : ℕ) :=
  ∑ k ∈ Finset.range N, ∑ j, (v j).active k

def midpoint (N : ℕ) :=
  ∑ k ∈ Finset.range N, ∑ j, (v j).exactSample k

theorem lower_eq (k : ℤ) :
    (lowerNum v k : ℝ) / g.denominator = (bundle v).lower (g.time k) := by
  rw [lowerNum,Int.cast_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => (v j).exact_lower k

theorem slack_eq (k : ℤ) :
    (slackNum v k : ℝ) / g.denominator = (bundle v).slack (g.time k) := by
  rw [slackNum,Int.cast_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => (v j).exact_slack k

theorem enclose {k : ℤ} (hk : 0 ≤ k) :
    0 ≤ (lowerNum v k : ℝ) / g.denominator ∧
    (lowerNum v k : ℝ) / g.denominator ≤ (bundle v).trueHeat (g.time k) ∧
    (bundle v).trueHeat (g.time k) ≤ (↑(lowerNum v k + slackNum v k) : ℝ) / g.denominator := by
  rw [Int.cast_add,add_div,lower_eq,slack_eq]
  exact (bundle v).enclose (g.time_nonneg hk)

theorem midpoint_enclosure (N : ℕ) :
    (midpointNum v N : ℝ) / g.sampleDen ≤ midpoint v N ∧
    midpoint v N ≤ (↑(midpointNum v N + midpointSlack v N) : ℝ) / g.sampleDen := by
  unfold midpointNum midpointSlack midpoint
  simp only [← Finset.sum_add_distrib,Int.cast_sum,Finset.sum_div]
  exact ⟨Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ((v j).sample_enclose k).1,
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ((v j).sample_enclose k).2⟩

/-- The displayed time difference for this channel uses the actual
integer midpoint rule. Its sampling error is signed. Only the swept
endpoint requires an enclosure when comparing to that same readout. -/
theorem signed_time (N : ℕ) :
    let stopped := (midpointNum v N : ℝ) / g.sampleDen
    let physical := (bundle v).trueHeat (g.time N)
    let est := stopped - (lowerNum v N : ℝ) / g.denominator
    stopped - physical ≤ est ∧
    est ≤ stopped - physical + (slackNum v N : ℝ) / g.denominator := by
  dsimp only
  obtain ⟨_,h,k⟩ := enclose v (Int.natCast_nonneg N)
  rw [Int.cast_add,add_div] at k
  exact ⟨sub_le_sub_left h _,by linarith only [k]⟩

end Series
end Kasumi.Grid.Incident

end

#print axioms Kasumi.Grid.Incident.Series.lower_eq
#print axioms Kasumi.Grid.Incident.Series.slack_eq
#print axioms Kasumi.Grid.Incident.Series.enclose
#print axioms Kasumi.Grid.Incident.Series.midpoint_enclosure
#print axioms Kasumi.Grid.Incident.Series.signed_time
