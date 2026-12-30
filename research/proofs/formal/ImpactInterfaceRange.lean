import ImpactInterfaceJets

/-! Exact conditional ambiguity with full access to both fields but no
global calibration of the thermal equation of state. Even all its second
derivatives at both traces are held fixed. Nonnegative reversible work is
an explicit restriction. One constitutive function realizes each candidate
uniformly over the entire shock. -/
noncomputable section
namespace Kasumi.Impact.Interface
open Coupled PhaseAffine

def totalHeat (A : Crystal) (d : ℝ) := compressionPower A d + shockPower A d

def possible (A : Crystal) (ν v : Vec) (d q : ℝ) :=
  ∃ (u : Caloric) (a b c : ℝ), 0 ≤ c ∧
    SecondOrder u (1-0) a (temperature A 0) ∧ SecondOrder u (1-d) b (temperature A d) ∧ ∀ x,
    SolidFront (crystal A ν v 0) (crystal A ν v d) x ν (speed A ν v d) u a b ∧
    isentropic (crystal A ν v 0) (crystal A ν v d) x ν (speed A ν v d) u a b = c ∧
    heating (crystal A ν v 0) (crystal A ν v d) x ν (speed A ν v d) u a b = q

variable (A : Crystal) {ν : Vec} (v : Vec) {d : ℝ}

theorem totalHeat_pos (hd : 0 < d) : 0 < totalHeat A d :=
  add_pos (crystal_heat A hd).1 (crystal_heat A hd).2.1

theorem totalHeat_lt (hw : A.p * d < A.T) :
    totalHeat A d < impedance A d * temperature A d := by
  unfold totalHeat compressionPower shockPower temperature
  linarith only [mul_lt_mul_of_pos_left hw (impedance_pos A d)]

theorem heat_bound (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1) {x : X}
    {c q j e : ℝ} {f : Vec} (hc : 0 ≤ c)
    (h : Law (crystal A ν v 0) (crystal A ν v d) x ν (speed A ν v d) c q j f e) :
    0 ≤ q ∧ q ≤ totalHeat A d := by
  obtain ⟨_,_,_,he,hq,hj⟩ := jump hn h
  have hm := (shock_family A v hn hd hu).2.2 x
  have ht : totalHeat A d = c + q + j := hm.2.2.2.2.2.2.symm.trans he
  exact ⟨hq,by linarith only [hc,hj,ht]⟩

theorem heat_range (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1)
    (hw : A.p * d < A.T) (q : ℝ) :
    possible A ν v d q ↔ 0 ≤ q ∧ q ≤ totalHeat A d := by
  have he (x : X) := (shock_family A v hn hd hu).2.2 x
  constructor
  · rintro ⟨u,a,b,c,hc,_,_,h⟩
    obtain ⟨t,hc',hq⟩ := h 0
    rw [←hq]
    exact heat_bound A v hn hd hu (hc'.symm ▸ hc) (.solid t)
  rintro ⟨hq,hmax⟩
  obtain ⟨z,hz⟩ := realize_heat A v hn hd hu hq (hmax.trans_lt (totalHeat_lt A hw))
  refine ⟨modified A d z,specificEntropy A 0,specificEntropy A d - z,totalHeat A d - q,
    sub_nonneg.mpr hmax,?_,?_,fun x => ⟨(hz x).1,?_,(hz x).2⟩⟩
  · simpa only [sub_zero,shift_left] using modified_second A hd z (Or.inl rfl)
  · simpa only [shift_right hd] using modified_second A hd z (Or.inr rfl)
  have hs := solid_thermal (hz x).1
  rw [(hz x).2] at hs
  exact eq_sub_of_add_eq (((he x).2.2.2.2.2.2.symm.trans hs).symm)

/-- Exact worst-case radius for any point estimate from these full
physical fields. There is no measurement noise in this experiment. -/
theorem caloric_minimax (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1)
    (hw : A.p * d < A.T) (estimate radius : ℝ) :
    (∀ q, possible A ν v d q → |q - estimate| ≤ radius) ↔
      |estimate - totalHeat A d / 2| + totalHeat A d / 2 ≤ radius := by
  have hp := (totalHeat_pos A hd).le
  rw [←le_sub_iff_add_le,abs_le]
  constructor
  · intro h
    have hl := (abs_le.mp (h 0 ((heat_range A v hn hd hu hw 0).mpr ⟨le_rfl,hp⟩))).1
    have hr := (abs_le.mp (h _ ((heat_range A v hn hd hu hw _).mpr ⟨hp,le_rfl⟩))).2
    constructor <;> linarith only [hl,hr]
  rintro ⟨hl,hr⟩ q hq
  obtain ⟨a,b⟩ := (heat_range A v hn hd hu hw q).mp hq
  rw [abs_le]
  constructor <;> linarith only [a,b,hl,hr]

theorem optimal_center (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1)
    (hw : A.p * d < A.T) (estimate : ℝ) :
    (∀ q, possible A ν v d q → |q-estimate| ≤ totalHeat A d / 2) ↔
      estimate = totalHeat A d / 2 := by
  rw [caloric_minimax A v hn hd hu hw]
  simp [sub_eq_zero]

end Kasumi.Impact.Interface
#print axioms Kasumi.Impact.Interface.totalHeat_pos
#print axioms Kasumi.Impact.Interface.totalHeat_lt
#print axioms Kasumi.Impact.Interface.heat_bound
#print axioms Kasumi.Impact.Interface.heat_range
#print axioms Kasumi.Impact.Interface.caloric_minimax
#print axioms Kasumi.Impact.Interface.optimal_center
