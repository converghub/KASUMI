import ImpactThresholdCaseLevel

/-! Without the threshold the two heat endpoints are rational. The low reading retains both. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Thermometer
open Quadratic Set

variable {h u q : ℝ}

def low : Weights (Side Bool) :=
  ⟨.inl (false,false),.inl (true,false),.inl (true,false),17,7/2,7/2⟩

def high : Weights (Side Bool) :=
  ⟨.inl (true,true),.inr true,.inr true,1,1,1⟩

theorem plain_low : Stationary (rows 1 1 0 A) (305/16) (11/4,11/4) low := by
  constructor
  · rintro (⟨(_|_),(_|_)⟩|(_|_)) <;>
      norm_num [rows,Quadratic.axis,Quadratic.lower,Quadratic.upper,supportPlane,A,eval,normSq]
  all_goals norm_num [rows,Quadratic.axis,low,Quadratic.lower,Quadratic.upper,supportPlane,A,
    gx,gy,eval,normSq]

theorem plain_high : Stationary (rows 1 1 0 A) (79/2) (7,0) high := by
  constructor
  · rintro (⟨(_|_),(_|_)⟩|(_|_)) <;>
      norm_num [rows,Quadratic.axis,Quadratic.lower,Quadratic.upper,supportPlane,A,eval,normSq]
  all_goals norm_num [rows,Quadratic.axis,high,Quadratic.lower,Quadratic.upper,supportPlane,A,
    gx,gy,eval,normSq]

theorem plain : Complete A 1 1 0 (305/16) (79/2) := by
  exact certify one_pos fits hidden plain_low plain_high
    (by norm_num [mass,rows,Quadratic.lower,low])
    (by norm_num [mass,rows,Quadratic.upper,Quadratic.axis,high])

theorem plain_heat :
    (∃ F, BoundedLaw 1 F ∧ Reads A F ∧ dissipation A false true F = q) ↔
      q ∈ Ioo (49/2) (719/16) := by
  constructor
  · rintro ⟨F,hf,hr,rfl⟩
    have he : F (pair 1 0) ∈ Ioo (305/16) (79/2) := plain.pointwise.subset ⟨F,hf,hr,rfl⟩
    rw [heat_eq hr]
    exact ⟨by linarith [he.2],by linarith [he.1]⟩
  rintro ⟨hl,hr⟩
  have he : 64-q ∈ Ioo (305/16) (79/2) := ⟨by linarith,by linarith⟩
  obtain ⟨F,hf,hA,hu⟩ := plain.pointwise.superset he
  exact ⟨F,hf,hA,by rw [heat_eq hA,hu,sub_sub_cancel]⟩

theorem cold_realization (hu : u ∈ Ioo (305/16) (79/2)) :
    ∃ F, BoundedLaw 1 F ∧ Reads A F ∧ F (pair 1 0) = u ∧ tval F (pair 1 0) < 11/4 := by
  let a := (79/2-u)/(79/2-305/16)
  let b := (u-305/16)/(79/2-305/16)
  have ha : 0 < a := div_pos (sub_pos.mpr hu.2) (by norm_num)
  have hb : 0 < b := div_pos (sub_pos.mpr hu.1) (by norm_num)
  have hab : a+b = 1 := by unfold a b; ring
  have he : a*(305/16)+b*(79/2) = u := by unfold a b; ring
  obtain ⟨f,hf,hr⟩ := tight_table one_pos fits
  have hl := plain_low.feasible
  have hh := plain_high.feasible
  rw [←sensor_zero] at hl hh
  obtain ⟨F,hF,hfit,he',hg⟩ := mix_law hf hr hl hh (by norm_num) ha hb hab
    (by dsimp; positivity) (by dsimp; positivity)
  dsimp at hg
  exact ⟨F,hF,reads_fits hr hfit,he'.trans he,by linarith⟩

theorem cold_heat (hh : 11/4 ≤ h) :
    (∃ F, BoundedLaw 1 F ∧ Reads A F ∧ tval F (pair 1 0) ≤ h ∧
      dissipation A false true F = q) ↔ q ∈ Ioo (49/2) (719/16) := by
  constructor
  · rintro ⟨F,hf,hr,_,he⟩
    exact plain_heat.mp ⟨F,hf,hr,he⟩
  rintro ⟨hl,hr⟩
  obtain ⟨F,hf,hA,hu,ht⟩ := cold_realization (u := 64-q) ⟨by linarith,by linarith⟩
  exact ⟨F,hf,hA,ht.le.trans hh,by rw [heat_eq hA,hu,sub_sub_cancel]⟩

theorem temperatures (T : ℝ) :
    (∃ F, BoundedLaw 1 F ∧ Reads A F ∧ tval F (pair 1 0) = T) ↔ T ∈ Ioo 0 critical := by
  constructor
  · rintro ⟨F,hf,hr,rfl⟩
    refine ⟨(hf _).1.gradient.2,?_⟩
    by_cases ht : 3 ≤ tval F (pair 1 0)
    · exact (delta_pos ht).mp (strict_delta ht (level_enter hf hr rfl))
    exact (not_le.mp ht).trans critical_gt
  rintro ⟨ht,hc⟩
  obtain ⟨f,hf,hr⟩ := tight_table one_pos fits
  have hl : Feasible (sensor 1 1 0 0 0 A) (28-3*critical/2) (4,critical) := by
    rintro (i|(_|_))
    · exact critical_point.feasible (.inl i)
    · exact critical_point.feasible (.inr false)
    simpa [sensor,threshold,eval] using (ht.trans hc).le
  have hh := plain_high.feasible
  rw [←sensor_zero] at hh
  let a := T/critical
  have ha : 0 < a := div_pos ht (ht.trans hc)
  have hb : 0 < 1-a := sub_pos.mpr ((div_lt_one (ht.trans hc)).mpr hc)
  have he : a*critical + (1-a)*0 = T := by
    rw [mul_zero,add_zero]
    exact div_mul_cancel₀ _ (ht.trans hc).ne'
  obtain ⟨F,hF,hfit,_,hg⟩ := mix_law hf hr hl hh (by linarith) ha hb
    (by ring) (by dsimp; positivity) (he.symm ▸ ht : 0 < a*critical + (1-a)*0)
  exact ⟨F,hF,reads_fits hr hfit,hg.trans he⟩

end Kasumi.Impact.Envelope.Thermometer
#print axioms Kasumi.Impact.Envelope.Thermometer.plain_low
#print axioms Kasumi.Impact.Envelope.Thermometer.plain_high
#print axioms Kasumi.Impact.Envelope.Thermometer.plain
#print axioms Kasumi.Impact.Envelope.Thermometer.plain_heat
#print axioms Kasumi.Impact.Envelope.Thermometer.cold_realization
#print axioms Kasumi.Impact.Envelope.Thermometer.cold_heat
#print axioms Kasumi.Impact.Envelope.Thermometer.temperatures
