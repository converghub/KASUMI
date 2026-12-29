import ImpactTwinIdentify

/-! Ordinary integrability of the one-record gauge in all reflection
regimes, including the constant and two-state gas profiles. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Film Set MeasureTheory Wedge

variable {S : Stack} {t x : ℝ} {f : ℝ → ℝ}

def outerMass (S : Stack) :=
  if S.gas.delta S.liquid.load = 0 then S.gas.post.ρ else (S.gas.out S.liquid.load).ρ

theorem two_state_mass (d : Setup) (u : Window S) (hn : 0 ≤ S.gas.delta S.liquid.load)
    (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish) (y z : ℝ) (hx : x ≤ S.water.v*t) :
    densityTrace (record d u) j i t y z x =
      if x ≤ lastRay S * t then S.gas.post.ρ else outerMass S := by
  let p : X := ![t,x,y,z]
  have hh : p 1 ≤ pos (path 0 0 S.water.v) (p 0) := by
    rw [path_pos,zero_add,sub_zero]
    exact hx
  change (sample (record d u) j i p).ρ p = _
  rw [Solution.observation,←Solution.field_phase,gas_selection d u j (z := p) ht he hh]
  change (mask (u.gas.atPoint p)).ρ p = _
  by_cases h : S.gas.delta S.liquid.load = 0
  · simp only [Window.gas,Incident.track,if_pos h,Row.atPoint,outerMass,ite_self]
    rfl
  simp only [Window.gas,Incident.track,if_neg h,Row.atPoint,Incident.packet,
    Row.east,Incident.middle,if_neg (not_lt.mpr hn),path_pos,zero_add,sub_zero,ite_self,
    outerMass,lastRay]
  change (mask (if x ≤ S.gas.tip S.liquid.load*t then S.incident else S.gasStar)).ρ p = _
  split <;> rfl

theorem trace_integrable (d : Setup) (u : Window S) (j i : Bool) (ht : 0 < t)
    (he : t ≤ u.finish) (y z : ℝ) (hf : ContinuousOn f (Icc u.left (S.water.v*t))) :
    IntervalIntegrable (fun x => f x * densityTrace (record d u) j i t y z x)
      volume u.left (S.water.v*t) := by
  have hl := u.left_neg.le.trans (mul_pos S.water.pos ht).le
  rcases lt_or_ge (S.gas.delta S.liquid.load) 0 with hn|hn
  · exact gauge_integrable d u hn j i ht he y z hl hf
  let μ := volume.restrict (Icc u.left (S.water.v*t))
  have hk (a : ℝ) : Integrable (fun x => f x * a) μ :=
    (hf.mul continuousOn_const).integrableOn_Icc
  have hi : IntegrableOn ((Iic (lastRay S*t)).piecewise (fun x => f x*S.gas.post.ρ)
      (fun x => f x*outerMass S)) (Icc u.left (S.water.v*t)) volume :=
    Integrable.piecewise measurableSet_Iic (hk _).integrableOn (hk _).integrableOn
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hl]
  refine hi.congr_fun ?_ measurableSet_Icc
  intro x hx
  dsimp only
  rw [two_state_mass d u hn j i ht he y z hx.2]
  simp only [piecewise,mem_Iic]
  split <;> rfl

theorem valid_gauge (d : Setup) (u : Window S) (j i : Bool) (ht : 0 < t)
    (he : t ≤ u.finish) (y z : ℝ) (hf : Continuous f) :
    IntervalIntegrable (fun x => f x * densityTrace (record d u) j i t y z x)
      volume u.left (S.liquid.v (receivedRise S.liquid S.depth (record d u))*t) := by
  rw [measured_rise]
  exact trace_integrable d u j i ht he y z hf.continuousOn

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.two_state_mass
#print axioms Kasumi.Impact.Echo.trace_integrable
#print axioms Kasumi.Impact.Echo.valid_gauge
