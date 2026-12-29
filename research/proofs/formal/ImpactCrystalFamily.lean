import ImpactCrystalConvex
import ImpactCrystalLax

/-! A single law describes an entire front. The two fields, their
temperature, and even their caloric second derivatives are prescribed.
Entropy is not observed. Both heat channels are strictly positive. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine

def irreversible (A : Crystal) (d z : ℝ) :=
  impedance A d * (temperature A d - Real.exp (specificEntropy A 0 + z))

structure Realization (A : Crystal) (ν v : Vec) (d q : ℝ) (u : Caloric) (a b : ℝ) : Prop where
  stable : Stable A u d
  left : Strip A d 1 a
  right : Strip A d (1-d) b
  entropy : a < b
  leftJet : SecondOrder u 1 a (temperature A 0)
  rightJet : SecondOrder u (1-d) b (temperature A d)
  lax : AxialLax A u d (dot ν v) (speed A ν v d) a b
  shock : 0 < q
  compression : 0 < totalHeat A d - q
  fields : ∀ x,
    SolidFront (crystal A ν v 0) (crystal A ν v d) x ν (speed A ν v d) u a b ∧
    0 < rate (crystal A ν v 0) x ν (speed A ν v d) * (b-a) ∧
    isentropic (crystal A ν v 0) (crystal A ν v d) x ν (speed A ν v d) u a b =
      totalHeat A d - q ∧
    heating (crystal A ν v 0) (crystal A ν v d) x ν (speed A ν v d) u a b = q

def compatible (A : Crystal) (ν v : Vec) (d q : ℝ) : Prop :=
  ∃ u a b, Realization A ν v d q u a b

variable (A : Crystal) {ν : Vec} (v : Vec) {d z q : ℝ}

theorem compatible_possible (h : compatible A ν v d q) : possible A ν v d q := by
  obtain ⟨u,a,b,r⟩ := h
  refine ⟨u,a,b,totalHeat A d - q,r.compression.le,?_,r.rightJet,
    fun x => ⟨(r.fields x).1,(r.fields x).2.2⟩⟩
  rw [sub_zero]
  exact r.leftJet

theorem baseline (d : ℝ) : irreversible A d 0 = shockPower A d := by
  rw [irreversible,add_zero,specificEntropy,Real.exp_log (temperature_pos A 0)]
  unfold shockPower temperature
  ring

theorem decreasing (d : ℝ) : StrictAnti (irreversible A d) := by
  intro z y h
  unfold irreversible
  apply mul_lt_mul_of_pos_left _ (impedance_pos A d)
  apply sub_lt_sub_left
  exact Real.exp_lt_exp.mpr (add_lt_add_left h _)

theorem irreversible_pos (hd : 0 < d) (hz : |z| ≤ window A d) :
    0 < irreversible A d z := by
  have h := (traces_in_strip A hd hz).2.2
  have hT := Real.exp_lt_exp.mpr (lt_sub_iff_add_lt.mp h)
  rw [show Real.exp (specificEntropy A d) = temperature A d from
    Real.exp_log (temperature_pos A d)] at hT
  exact mul_pos (impedance_pos A d) (sub_pos.mpr hT)

theorem compression_floor (hd : 0 < d) (hz : |z| ≤ window A d) :
    3/4 * compressionPower A d ≤ totalHeat A d - irreversible A d z := by
  have hc : temperature A 0 ≤ ceiling A d := by
    have h := (traces_in_strip A hd hz).1.2.2
    have hg := gap_pos A hd
    have h' := Real.exp_le_exp.mpr
      (show specificEntropy A 0 ≤ specificEntropy A d + gap A d by linarith)
    rwa [show Real.exp (specificEntropy A 0) = temperature A 0 from Real.exp_log
      (temperature_pos A 0)] at h'
  have hT := temperature_pos A 0
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) hT.le
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs z) hT.le
  have h₃ := mul_le_mul_of_nonneg_right hc (abs_nonneg z)
  have h₄ : -(A.p*d)/4 ≤ temperature A 0 * Real.exp z - temperature A 0 := by
    linarith only [h₁,h₂,h₃,pressure_budget A hz]
  rw [totalHeat,←baseline,irreversible,irreversible,add_zero,Real.exp_add,
    specificEntropy,Real.exp_log hT,compressionPower]
  linarith only [mul_le_mul_of_nonneg_left h₄ (impedance_pos A d).le]

theorem realization (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1)
    (hz : |z| ≤ window A d) :
    Realization A ν v d (irreversible A d z) (modified A d z)
      (specificEntropy A 0) (specificEntropy A d - z) := by
  obtain ⟨hl,hr,h⟩ := traces_in_strip A hd hz
  refine ⟨stable A hd hu hz,hl,hr,h,?_,?_,axial_lax A hd hu z (dot ν v),
    irreversible_pos A hd hz,?_,fun x => ?_⟩
  · simpa only [sub_zero,shift_left] using modified_second A hd z (Or.inl rfl)
  · simpa only [shift_right hd] using modified_second A hd z (Or.inr rfl)
  · exact (mul_pos (by norm_num : (0:ℝ) < 3/4)
      (crystal_heat A hd).1).trans_le (compression_floor A hd hz)
  have hf := modified_front A v hn hd hu (lt_sub_iff_add_lt.mp h).le x
  have hq := modified_heat A (ν:=ν) v hd z x
  refine ⟨hf,?_,?_,hq⟩
  · rw [upstream_rate]
    exact mul_pos (impedance_pos A d) (sub_pos.mpr h)
  have hj := solid_thermal hf
  rw [hq] at hj
  exact eq_sub_of_add_eq (hj.symm.trans ((shock_family A v hn hd hu).2.2 x).2.2.2.2.2.2)

/-- Distinct shifts genuinely change the constitutive law at one common
material state, on the isentrope used for the split. -/
theorem law_injective (hd : 0 < d) :
    Function.Injective (modified A d) := by
  intro z y h
  have he := congrArg (fun u : Caloric => u.U (1-d) (specificEntropy A 0)) h
  simp only [modified,shift_right hd,add_left_inj] at he
  exact add_left_cancel (Real.exp_injective he)

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.compatible_possible
#print axioms Kasumi.Impact.CrystalStability.baseline
#print axioms Kasumi.Impact.CrystalStability.decreasing
#print axioms Kasumi.Impact.CrystalStability.irreversible_pos
#print axioms Kasumi.Impact.CrystalStability.compression_floor
#print axioms Kasumi.Impact.CrystalStability.realization
#print axioms Kasumi.Impact.CrystalStability.law_injective
