import ImpactEntropicFixed

/-! The extra thermometer can sample the actual coupled gas field.
A point strictly behind the incident shock and strictly inside
the window is computed from the recorded start and shot speed.
Both the point and the threshold are independent of the hidden gas. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Coupled Echo Film Wedge Real

def station (r : Datum) : X :=
  ![r.capture.start/2,3*(r.shot.speed*r.capture.start)/4,1/2,1/2]

theorem station_location (m : Trial) :
    let z := station (observed m)
    m.u.inside z ∧ z 0 < 0 ∧ z 1 < m.S.gas.s*z 0 := by
  have h := m.u.early
  have hs : m.S.gas.s = m.o.speed := (congrArg Incident.s m.gas).trans m.fit.s
  have hn := mul_neg_of_pos_of_neg m.S.gas.speed_pos h
  have h₁ : m.u.start < m.u.start/2 := by linarith only [h]
  have h₂ : m.u.start/2 < 0 := by linarith only [h]
  have h₃ : m.S.gas.s*m.u.start < 3*(m.o.speed*m.u.start)/4 := by
    rw [←hs]
    linarith only [hn]
  have h₄ : 3*(m.o.speed*m.u.start)/4 < m.S.gas.s*(m.u.start/2) := by
    rw [←hs]
    linarith only [hn]
  have h₅ := mul_neg_of_pos_of_neg m.S.gas.speed_pos h₂
  have he : (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1 := by norm_num
  exact ⟨⟨h₁,h₂.trans (m.S.time_pos.trans m.u.late),m.u.initial.trans_lt h₃,
    (h₄.trans h₅).trans (m.S.deep.trans m.u.right_gt),he.1,he.2,he⟩,h₂,h₄⟩

theorem post_region (m : Trial) (j i : Bool) {z : X} (ht : z 0 < 0)
    (hx : z 1 < m.S.gas.s*z 0) :
    (Solution.field m.d m.u j i z).θ z = hot m.o m.a := by
  have hr := hx.trans (mul_neg_of_pos_of_neg m.S.gas.speed_pos ht)
  have h : Solution.field m.d m.u j i z = m.S.incident := by
    simp only [Solution.field,ite_apply,Release.field,Film.field,if_pos (ht.trans m.S.time_pos).le,
      if_pos ht.le,waiting,sheet,initialGas,Row.atPoint,Row.east,still_pos,if_pos hr.le,
      path_pos,zero_add,sub_zero,if_pos hx.le,ite_self]
  rw [h,Stack.incident,m.gas]
  rfl

def atStation (j i : Bool) (m : Trial) :=
  let z := station (observed m)
  log ((Solution.field m.d m.u j i z).θ z)

def switchAt (j i : Bool) (m : Trial) : ℝ :=
  let o := (observed m).shot
  if atStation j i m ≤ thermalReading o (vertex o) then -1 else 1

theorem station_sensor (j i : Bool) : atStation j i = logTemperature := by
  funext m
  obtain ⟨_,ht,hx⟩ := station_location m
  exact congrArg log (post_region m j i ht hx)

theorem station_switch (j i : Bool) : switchAt j i = branchBit := by
  funext m
  rw [switchAt,thermal_bit,station_sensor]
  rfl

theorem station_guarantees {o : Shot} {R : Fluid} (hr : R.p = o.p) (C : Controls)
    (j i : Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    (∃ Q, factor Set.univ (atStation j i) isolated ε (exp ε) Q) ∧
    ((∃ Q, decodes (fixed o R C) (atStation j i) ε Q) ↔
      ε = 0 ∨ R.Z o.d ≠ o.Z ∨ identifies o) ∧
    ((∃ Q, decodes (fixed o R C) (switchAt j i) ε Q) ↔
      ε < 1 ∨ R.Z o.d ≠ o.Z ∨ identifies o) := by
  rw [station_switch,station_sensor]
  exact ⟨thermometer_guarantee _ ε,fixed_thermometer hr C hε,fixed_bit hr C ε⟩

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.station_location
#print axioms Kasumi.Impact.Entropic.post_region
#print axioms Kasumi.Impact.Entropic.station_sensor
#print axioms Kasumi.Impact.Entropic.station_switch
#print axioms Kasumi.Impact.Entropic.station_guarantees
