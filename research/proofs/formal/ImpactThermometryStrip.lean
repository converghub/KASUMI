import ImpactThresholdCaseSharp

/-! Bounds on the hidden energy from the temperature alone.
The two lower rows balance at pressure 11/2 - T. The second upper row peaks at 7. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Thermometer
open Quadratic Filter Set

variable {P T u s t : ℝ} {F : Plane → ℝ}

def levelLo (T : ℝ) := 305/16 + (T-11/4)^2
def levelHi (T : ℝ) := 79/2 - 2*T - T^2/2

theorem level_width (T : ℝ) :
    levelHi T - levelLo T = 179/12 - 3/2*(T-7/6)^2 := by
  unfold levelHi levelLo
  ring

theorem level_gap (ht : 0 ≤ T) (hm : T ≤ 7/4) : levelLo T < levelHi T := by
  unfold levelLo levelHi
  nlinarith [mul_nonneg ht (sub_nonneg.mpr hm)]

theorem levelLo_anti (hst : s < t) (ht : t ≤ 11/4) : levelLo t < levelLo s := by
  unfold levelLo
  linarith only [mul_pos (sub_pos.mpr hst) (show 0 < 11/2-t-s by linarith)]

theorem levelHi_anti (hs : 0 ≤ s) (hst : s < t) : levelHi t < levelHi s := by
  unfold levelHi
  linarith only [mul_pos (sub_pos.mpr hst) (show 0 < 4+t+s by linarith)]

theorem strip_lower (ht : 0 < T) (hc : T < critical)
    (ha : 0 < eval (Quadratic.lower 1 1 0 (A false)) u (P,T))
    (hb : 0 < eval (Quadratic.lower 1 1 0 (A true)) u (P,T)) :
    levelLo T + (P+T-11/2)^2/2 < u := by
  have hb' : 0 < 9/2-T := by
    unfold critical at hc
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 57)]
  simp [Quadratic.lower,eval,supportPlane,normSq,A] at ha hb
  unfold levelLo
  linarith only [mul_lt_mul_of_pos_left ha (show 0 < 3/2+T by linarith),
    mul_lt_mul_of_pos_left hb hb']

theorem strip_upper (hb : 0 < eval (Quadratic.upper 1 1 0 (A true)) u (P,T)) :
    u < levelHi T - (P-7)^2/2 := by
  simp [Quadratic.upper,eval,normSq,A] at hb
  unfold levelHi
  linarith

theorem joint_strip (hf : BoundedLaw 1 F) (hr : Reads A F) :
    let P := pval F (pair 1 0)
    let T := tval F (pair 1 0)
    F (pair 1 0) ∈ Ioo (levelLo T + (P+T-11/2)^2/2) (levelHi T - (P-7)^2/2) := by
  have ht := (temperatures _).mp ⟨F,hf,hr,rfl⟩
  have hs (i : Bool) :
      0 < slack 1 (pair 1 0) (F (pair 1 0)) F (site (A i))
        (pval F (pair 1 0),tval F (pair 1 0)) :=
    (slack_pos _ _).mpr (allows_of_fit one_pos hf (fun _ _ => EventuallyEq.rfl) hidden _ ⟨i,rfl⟩)
  have ha := hs false
  have hb := hs true
  rw [slack_rows hr,lt_min_iff] at ha hb
  exact ⟨strip_lower ht.1 ht.2 ha.1 hb.1,strip_upper hb.2⟩

theorem energy_strip (hf : BoundedLaw 1 F) (hr : Reads A F) :
    F (pair 1 0) ∈ Ioo (levelLo (tval F (pair 1 0))) (levelHi (tval F (pair 1 0))) := by
  obtain ⟨hl,hh⟩ := joint_strip hf hr
  exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hl,
    lt_of_lt_of_le hh (sub_le_self _ (by positivity))⟩

end Kasumi.Impact.Envelope.Thermometer
#print axioms Kasumi.Impact.Envelope.Thermometer.level_width
#print axioms Kasumi.Impact.Envelope.Thermometer.level_gap
#print axioms Kasumi.Impact.Envelope.Thermometer.levelLo_anti
#print axioms Kasumi.Impact.Envelope.Thermometer.levelHi_anti
#print axioms Kasumi.Impact.Envelope.Thermometer.strip_lower
#print axioms Kasumi.Impact.Envelope.Thermometer.strip_upper
#print axioms Kasumi.Impact.Envelope.Thermometer.joint_strip
#print axioms Kasumi.Impact.Envelope.Thermometer.energy_strip
