import ImpactThresholdCaseData

/-! Three active inequalities pin each extremal quote. Both certificates coalesce at criticality. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Thermometer
open Quadratic Set

variable {h x u P T : ℝ}

def weights (h x : ℝ) : Weights (Side Bool) :=
  ⟨.inl (false,false),.inl (true,true),.inr true,
    3-x,3+x,(h-1)*(3-x)+(2+h)*(3+x)⟩

theorem signed_mass (h x : ℝ) :
    mass (sensor 1 1 0 0 h A) (weights h x) = -2*x := by
  simp [mass,weights,sensor,threshold,Quadratic.lower,Quadratic.upper]
  ring

theorem stationary (hh : 3 ≤ h) (hx : x^2 = delta h) :
    Stationary (sensor 1 1 0 0 h A) (28-3*h/2+3*x) (4+x,h) (weights h x) := by
  unfold delta at hx
  have hl : -3/2 < x := by nlinarith
  have hr : x < 3/2 := by nlinarith
  have ha : 0 < 3-x := by linarith
  have hb : 0 < 3+x := by linarith
  have hc : 0 < (h-1)*(3-x)+(2+h)*(3+x) :=
    add_pos (mul_pos (by linarith) ha) (mul_pos (by linarith) hb)
  refine ⟨?_,ha,hb,hc,?_,?_,?_,?_,?_⟩
  · rintro (⟨(_|_),(_|_)⟩|(_|_)) <;>
      simp [sensor,threshold,Quadratic.lower,Quadratic.upper,supportPlane,A,eval,normSq] <;>
      linarith
  all_goals simp [sensor,threshold,Quadratic.lower,Quadratic.upper,supportPlane,A,
    weights,eval,normSq,gx,gy] <;> first | ring1 | linarith

theorem closed_necessary (hh : 3 ≤ h)
    (hf : Feasible (sensor 1 1 0 0 h A) u (P,T)) :
    h ≤ T ∧ T ≤ critical ∧ (P-4)^2 ≤ delta T := by
  have ht := hf (.inr true)
  change 0 ≤ eval (threshold 0 h true) u (P,T) at ht
  rw [threshold_rows.2,sub_nonneg] at ht
  have hp := add_nonneg (hf (.inl (false,false))) (hf (.inl (true,true)))
  rw [slack_sum,sub_nonneg] at hp
  refine ⟨ht,?_,hp⟩
  have hd := (sq_nonneg _).trans hp
  rw [delta_factor] at hd
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hd (by linarith [critical_gt]))

theorem critical_point :
    Stationary (sensor 1 1 0 0 critical A) (28-3*critical/2)
      (4,critical) (weights critical 0) := by
  simpa using stationary critical_gt.le (x := 0) (by simp [delta_factor])

theorem critical_closed :
    Feasible (sensor 1 1 0 0 critical A) u (P,T) ↔
      u = 28-3*critical/2 ∧ P = 4 ∧ T = critical := by
  constructor
  · intro hf
    obtain ⟨ht,ht',hp⟩ := closed_necessary critical_gt.le hf
    obtain rfl := ht'.antisymm ht
    rw [delta_factor,sub_self,zero_mul] at hp
    have he : P = 4 := by nlinarith
    subst P
    refine ⟨?_,rfl,rfl⟩
    have hl := hf (weights critical 0).i
    have hr := hf (weights critical 0).j
    have hi := critical_point.ei
    have hj := critical_point.ej
    simp [weights,sensor,Quadratic.lower,Quadratic.upper,eval] at hl hr hi hj
    linarith
  rintro ⟨rfl,rfl,rfl⟩
  exact critical_point.feasible

end Kasumi.Impact.Envelope.Thermometer
#print axioms Kasumi.Impact.Envelope.Thermometer.signed_mass
#print axioms Kasumi.Impact.Envelope.Thermometer.stationary
#print axioms Kasumi.Impact.Envelope.Thermometer.closed_necessary
#print axioms Kasumi.Impact.Envelope.Thermometer.critical_point
#print axioms Kasumi.Impact.Envelope.Thermometer.critical_closed
