import ImpactCurvedObserve

/-! The irreversible fraction of a net thermal measurement is always
strictly between zero and one. Already at fixed ratio of specific heats
two, varying only the incident Mach number attains the whole open interval. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine

def fraction (p : Params) := Crossing.heatFactor p / coeff p

theorem fraction_between (p : Params) : fraction p ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (Crossing.factor_pos p) (coeff_pos p),
    (div_lt_one (coeff_pos p)).mpr (lt_add_of_pos_left _ (work_positive p))⟩

theorem share (H : Sheet) (f g : Profile) (p : Params) (D : ℝ)
    {φ : Scalar} (hp : Test φ) :
    reading H f g p D φ = fraction p * Flow.observed (mesh H f g p D) φ := by
  rw [reading_integral H f g p D hp,fraction,raw H f g p D hp,←mul_assoc,
    div_mul_cancel₀ _ (coeff_pos p).ne']

variable (p : Params)

theorem work_two (h : p.γ = 2) :
    Crossing.reversibleFactor p = p.M * (p.M^2-1) / (p.M^2+2) := by
  have hd := (down p).density
  have hm := zero_lt_one.trans p.incident
  rw [Crossing.reversibleFactor,h,two_mul,Real.exp_add,Real.exp_log hd]
  simp only [up,down,h]
  field_simp
  ring

theorem coeff_two (h : p.γ = 2) :
    coeff p = (p.M^2-1)*(2*p.M^2+1)/(9*p.M) := by
  have hm := zero_lt_one.trans p.incident
  rw [coeff,Crossing.heatFactor,add_sub_cancel]
  simp only [up,down,h]
  field_simp
  ring

theorem fraction_two (h : p.γ = 2) :
    fraction p = 2*(p.M^2-1)^2 / (2*(p.M^2-1)^2+9*p.M^2) := by
  have hm := zero_lt_one.trans p.incident
  have hs : 0 < p.M^2-1 := by nlinarith [p.incident]
  have hh : Crossing.heatFactor p = coeff p - Crossing.reversibleFactor p := by
    rw [coeff,add_sub_cancel_left]
  rw [fraction,hh,coeff_two p h,work_two p h]
  field_simp
  ring

theorem fraction_injective {q : Params} (hp : p.γ = 2) (hq : q.γ = 2)
    (h : fraction p = fraction q) : p.M = q.M := by
  have a := zero_lt_one.trans p.incident
  have b := zero_lt_one.trans q.incident
  rw [fraction_two p hp,fraction_two q hq,div_eq_div_iff (by positivity) (by positivity)] at h
  have e : (p.M^2-q.M^2)*(p.M^2*q.M^2-1) = 0 := by
    linear_combination h / 18
  have d : 1 < p.M^2*q.M^2 :=
    one_lt_mul_of_lt_of_le (by nlinarith [p.incident]) (by nlinarith [q.incident])
  have r := (mul_eq_zero.mp e).resolve_right (sub_pos.mpr d).ne'
  nlinarith

theorem mach_squared {k : ℝ} (hk : 0 < k) :
    ∃ M : ℝ, 1 < M ∧ (M^2-1)^2 = k*M^2 := by
  let r := Real.sqrt (k^2 + 4*k)
  let x := 1 + (k+r)/2
  have hx : 1 < x := lt_add_of_pos_right _ (by unfold r; positivity)
  have hr : r^2 = k^2+4*k := Real.sq_sqrt (by positivity)
  refine ⟨Real.sqrt x,by simpa using Real.sqrt_lt_sqrt zero_le_one hx,?_⟩
  rw [Real.sq_sqrt (zero_lt_one.trans hx).le]
  unfold x
  linear_combination hr / 4

theorem fraction_onto {θ : ℝ} (h : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ q : Params, q.γ = 2 ∧ fraction q = θ := by
  have a := h.1
  have b := sub_pos.mpr h.2
  obtain ⟨M,hM,he⟩ := mach_squared (k := 9*θ/(2*(1-θ))) (by positivity)
  let q : Params := ⟨2,M,by norm_num,hM⟩
  refine ⟨q,rfl,?_⟩
  have hm := zero_lt_one.trans hM
  rw [fraction_two q rfl,show q.M = M from rfl,he]
  field_simp
  ring

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.fraction_between
#print axioms Kasumi.Impact.Atlas.Curved.share
#print axioms Kasumi.Impact.Atlas.Curved.work_two
#print axioms Kasumi.Impact.Atlas.Curved.coeff_two
#print axioms Kasumi.Impact.Atlas.Curved.fraction_two
#print axioms Kasumi.Impact.Atlas.Curved.fraction_injective
#print axioms Kasumi.Impact.Atlas.Curved.mach_squared
#print axioms Kasumi.Impact.Atlas.Curved.fraction_onto
