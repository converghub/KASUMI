import ImpactTimeline

/-! No hidden term at either interaction. The time slices are paired
before integration against the test is specialized to constants. -/
noncomputable section
namespace Kasumi.Impact.Window
open Coupled Wedge

variable {S : Stack} (w : Window S) (j : Channel) (φ : Scalar)

theorem gas_at_zero :
    w.gas.sectionAt j φ 0 =
      slice 0 w.left 0 (test φ (j.flow S.incident)) := by
  rw [gas,Incident.track_start _ _ _ _ _ _ _ _ _ (path_start 0 0 _),still_pos]
  rfl

theorem liquid_at_arrival (S : Stack) :
    (liquid S).sectionAt j φ S.arrive =
      slice S.arrive (S.water.v*S.arrive) S.depth (test φ (j.flow S.transmitted)) := by
  rw [liquid,Incident.track_start _ _ _ _ _ _ _ _ _ (path_start S.depth S.arrive _),
    path_pos,zero_add,sub_zero]
  rfl

theorem first_event : w.before.sectionAt j φ 0 = w.during.sectionAt j φ 0 := by
  have h := w.gas_at_zero j φ
  unfold Row.sectionAt at h
  simp only [before,during,Row.sectionAt,Row.volume,path_start,still_pos,h,
    slice_zero,zero_add,add_zero]
  ring

theorem second_event :
    w.during.sectionAt j φ S.arrive = w.after.sectionAt j φ S.arrive := by
  have h := liquid_at_arrival j φ S
  unfold Row.sectionAt at h
  simp only [after,during,solid,Row.sectionAt,Row.volume,h,still_pos,path_start,
    path_pos,sub_zero,zero_add,S.timing,sub_self,mul_zero,add_zero,slice_zero]

def each (F : Row → ℝ → ℝ → ℝ) :=
  F w.before w.start 0 + F w.during 0 S.arrive + F w.after S.arrive w.finish

def testing := w.each fun R a b => R.weak a b j φ
def boundary := w.each fun R a b => R.outward a b j φ
def initialData := w.before.sectionAt j φ w.start
def finalData := w.after.sectionAt j φ w.finish
def work := w.each fun R a b => R.reversible a b φ
def heat := w.each fun R a b => R.heat a b φ

theorem weak (h : S.Oriented) (hp : ContDiff ℝ 1 φ) :
    w.testing j φ + j.weight * (w.work φ + w.heat φ) =
      w.finalData j φ - w.initialData j φ + w.boundary j φ := by
  have p := Row.balance w.early w.before_valid j hp
  have q := Row.balance S.time_pos w.during_valid j hp
  have r := Row.balance w.late (w.after_valid h) j hp
  rw [w.first_event] at p
  rw [w.second_event] at q
  unfold testing work heat finalData initialData boundary each
  linear_combination p + q + r

theorem heat_nonneg (h : S.Oriented) (hp : ∀ z, 0 ≤ φ z) : 0 ≤ w.heat φ :=
  add_nonneg (add_nonneg (Row.heat_nonneg w.before_valid hp)
    (Row.heat_nonneg w.during_valid hp)) (Row.heat_nonneg (w.after_valid h) hp)

theorem conserved (h : S.Oriented) (hp : ContDiff ℝ 1 φ) (hj : j ≠ .caloric) :
    w.testing j φ = w.finalData j φ - w.initialData j φ + w.boundary j φ := by
  have e : j.weight = 0 := by cases j <;> first | rfl | contradiction
  simpa only [e,zero_mul,add_zero] using w.weak j φ h hp

theorem budget (h : S.Oriented) :
    w.finalData j 1 - w.initialData j 1 + w.boundary j 1 =
      j.weight * (w.work 1 + w.heat 1) := by
  have h0 : w.testing j 1 = 0 := by simp [testing,each,Row.constant]
  rw [←w.weak j 1 h contDiff_const,h0,zero_add]

end Kasumi.Impact.Window
#print axioms Kasumi.Impact.Window.gas_at_zero
#print axioms Kasumi.Impact.Window.liquid_at_arrival
#print axioms Kasumi.Impact.Window.first_event
#print axioms Kasumi.Impact.Window.second_event
#print axioms Kasumi.Impact.Window.weak
#print axioms Kasumi.Impact.Window.heat_nonneg
#print axioms Kasumi.Impact.Window.conserved
#print axioms Kasumi.Impact.Window.budget
