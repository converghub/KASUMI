import ImpactQuadraticThreshold

/-! Two rational shock readings. A strict temperature test is made only at the hidden corner. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Thermometer
open Quadratic Set

def A : Bool → Reading
  | false => ⟨17,0,0,1,1⟩
  | true => ⟨1,9,64,7,7⟩

theorem compressive : Compressive A false true := by
  norm_num [Compressive,A]

theorem fits : FitsTable 1 A := by
  constructor
  · rintro (_|_) <;> norm_num [A]
  rintro (_|_) (_|_) <;> norm_num [supportPlane,penalty,A]

theorem hidden : pair 1 0 ∉ range (site ∘ A) := by
  rintro ⟨(_|_),he⟩
  · have ht := congrArg (fun x : Plane => x 0) he
    norm_num [site,A,fst] at ht
  have hs := congrArg (fun x : Plane => x 1) he
  norm_num [site,A,snd] at hs

def models (h : ℝ) (F : Plane → ℝ) :=
  BoundedLaw 1 F ∧ Reads A F ∧ h < tval F (pair 1 0)

theorem models_iff {h u : ℝ} (hh : 0 ≤ h) :
    (∃ F, models h F ∧ F (pair 1 0) = u) ↔ Strict (sensor 1 1 0 0 h A) u := by
  rw [← sensor_iff one_pos le_rfl hh fits hidden]
  constructor
  · rintro ⟨F,⟨hf,hr,ht⟩,he⟩
    exact ⟨F,⟨hf,neg_pos.mpr (hf _).1.gradient.1,ht⟩,hr,he⟩
  rintro ⟨F,⟨hf,_,ht⟩,hr,he⟩
  exact ⟨F,⟨hf,hr,ht⟩,he⟩

theorem heat_eq {F : Plane → ℝ} (hf : Reads A F) :
    dissipation A false true F = 64 - F (pair 1 0) := by
  rw [dissipation,(hf true).1]
  rfl

def delta (h : ℝ) := 14 - h - h^2

def critical := (Real.sqrt 57 - 1) / 2

theorem critical_gt : 3 < critical := by
  unfold critical
  nlinarith [Real.sqrt_nonneg 57,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 57)]

theorem delta_factor (h : ℝ) :
    delta h = (critical-h)*(critical+h+1) := by
  unfold delta critical
  linear_combination -1/4 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 57)

theorem delta_pos {h : ℝ} (hh : 3 ≤ h) :
    0 < delta h ↔ h < critical := by
  rw [delta_factor,mul_pos_iff_of_pos_right (by linarith [critical_gt] : 0 < critical+h+1),sub_pos]

theorem slack_sum (h u P T : ℝ) :
    eval (sensor 1 1 0 0 h A (.inl (false,false))) u (P,T) +
    eval (sensor 1 1 0 0 h A (.inl (true,true))) u (P,T) = delta T - (P-4)^2 := by
  simp [sensor,eval,Quadratic.lower,Quadratic.upper,supportPlane,normSq,A,delta]
  ring

theorem strict_delta {h u : ℝ} (hh : 3 ≤ h) (hs : Strict (sensor 1 1 0 0 h A) u) :
    0 < delta h := by
  obtain ⟨⟨P,T⟩,hr⟩ := hs
  have ht : h < T := by
    have ht := hr (.inr true)
    change 0 < eval (threshold 0 h true) u (P,T) at ht
    rw [threshold_rows.2,sub_pos] at ht
    exact ht
  have hp := add_pos (hr (.inl (false,false))) (hr (.inl (true,true)))
  rw [slack_sum] at hp
  exact (delta_pos hh).mpr (ht.trans ((delta_pos (hh.trans ht.le)).mp
    (lt_of_le_of_lt (sq_nonneg _) (sub_pos.mp hp))))

end Kasumi.Impact.Envelope.Thermometer
#print axioms Kasumi.Impact.Envelope.Thermometer.compressive
#print axioms Kasumi.Impact.Envelope.Thermometer.fits
#print axioms Kasumi.Impact.Envelope.Thermometer.hidden
#print axioms Kasumi.Impact.Envelope.Thermometer.models_iff
#print axioms Kasumi.Impact.Envelope.Thermometer.heat_eq
#print axioms Kasumi.Impact.Envelope.Thermometer.critical_gt
#print axioms Kasumi.Impact.Envelope.Thermometer.delta_factor
#print axioms Kasumi.Impact.Envelope.Thermometer.delta_pos
#print axioms Kasumi.Impact.Envelope.Thermometer.slack_sum
#print axioms Kasumi.Impact.Envelope.Thermometer.strict_delta
