import ImpactPopulationPosterior

/-! Exact support functions with arbitrary bias. An integral of shock plus work has zero caloric uncertainty, and equal weights kill the numerical uncertainty. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

open Control Film

variable (V : Region E)

variable {h r s : ℝ}

def covers (T : Set Table) (w : Table) (a d : ℝ) := ∀ m ∈ T, |a - w ⬝ᵥ m| ≤ d

theorem weighted_iff (D Q : ℝ) (w : Table) (hh : 0 ≤ h) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (a d : ℝ) :
    covers (surround V D Q h r s) w a d ↔
      |a - w ⬝ᵥ entries V D Q 0 0| + radius w h r s ≤ d := by
  constructor
  · intro ht
    obtain ⟨b,u,v,hb,hu,hv,hp,hm⟩ := opposite V w D Q hh hr hs
    have h₁ := (abs_le.mp (ht _ ⟨b,u,v,hb,hu,hv,rfl⟩)).1
    have h₂ := (abs_le.mp (ht (entries V D (Q-b) (-u) (-v)) ⟨-b,-u,-v,by rwa [abs_neg],by rwa [abs_neg],
      by rwa [abs_neg],by rw [sub_eq_add_neg]⟩)).2
    rw [←le_sub_iff_add_le,abs_le]
    rw [hp] at h₁
    rw [hm] at h₂
    constructor <;> linarith only [h₁,h₂]
  · rintro hd _ ⟨b,u,v,hb,hu,hv,rfl⟩
    have he := weighted V w D (show |Q+b-Q| ≤ h by simpa using hb) hu hv
    rw [abs_sub_comm] at he
    exact (abs_sub_le _ (w ⬝ᵥ entries V D Q 0 0) _).trans ((add_le_add le_rfl he).trans hd)

theorem radius_zero {w : Table} (hh : 0 < h) (hr : 0 < r) (hs : 0 < s) :
    radius w h r s = 0 ↔ w 0 = w 8 ∧ w 5 = w 6 ∧ w 6 = w 7 := by
  simp only [radius,Film.margin,add_eq_zero_iff_of_nonneg
    (mul_nonneg (abs_nonneg _) hh.le)
    (add_nonneg (mul_nonneg (abs_nonneg _) hr.le) (mul_nonneg (abs_nonneg _) hs.le)),
    add_eq_zero_iff_of_nonneg (mul_nonneg (abs_nonneg _) hr.le)
      (mul_nonneg (abs_nonneg _) hs.le),
    mul_eq_zero,abs_eq_zero,hh.ne',hr.ne',hs.ne',or_false,sub_eq_zero]

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.weighted_iff
#print axioms Kasumi.Impact.Atlas.Calorimetry.radius_zero
