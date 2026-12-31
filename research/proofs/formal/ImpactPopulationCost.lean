import ImpactPopulationNine

/-! Sharp support for a reported combination of heat, signed errors and reversible work. Exactly three coefficient differences matter. -/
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

def radius (w : Table) (h r s : ℝ) :=
  |w 0-w 8| * h + Film.margin r s (w 5) (w 6) (w 7)

def widths (h r s : ℝ) : Table := ![h,0,0,0,0,r,r+s,s,h]

variable {h r s Q T u v : ℝ}

theorem series (w : Table) (D Q T u v : ℝ) :
    w ⬝ᵥ entries V D Q u v - w ⬝ᵥ entries V D T 0 0 =
      (w 0 - w 8) * (Q-T) + (w 5-w 6)*u + (w 6-w 7)*v := by
  simp [dotProduct,entries,Fin.sum_univ_succ]
  ring

theorem weighted (w : Table) (D : ℝ) (hq : |Q-T| ≤ h) (hu : |u| ≤ r) (hv : |v| ≤ s) :
    |w ⬝ᵥ entries V D Q u v - w ⬝ᵥ entries V D T 0 0| ≤ radius w h r s := by
  rw [series,radius,Film.margin,←add_assoc]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  all_goals rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by assumption) (abs_nonneg _)

theorem simultaneous (D : ℝ) (hq : |Q-T| ≤ h) (hu : |u| ≤ r) (hv : |v| ≤ s) :
    ∀ j, |entries V D Q u v j - entries V D T 0 0 j| ≤ widths h r s j := by
  have he : |v-u| ≤ r+s := (abs_sub _ _).trans ((add_le_add hv hu).trans_eq (add_comm _ _))
  intro j
  fin_cases j <;> simp [entries,widths,hq,hu,hv,he]
  simpa only [sub_sub_sub_cancel_left,abs_sub_comm] using hq

theorem opposite (w : Table) (D Q : ℝ) (hh : 0 ≤ h) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ a u v, |a| ≤ h ∧ |u| ≤ r ∧ |v| ≤ s ∧
    w ⬝ᵥ entries V D (Q+a) u v = w ⬝ᵥ entries V D Q 0 0 + radius w h r s ∧
    w ⬝ᵥ entries V D (Q-a) (-u) (-v) = w ⬝ᵥ entries V D Q 0 0 - radius w h r s := by
  obtain ⟨a,ha,h1⟩ := extremizer (w 0-w 8) h hh
  obtain ⟨u,hu,h2⟩ := extremizer (w 5-w 6) r hr
  obtain ⟨v,hv,h3⟩ := extremizer (w 6-w 7) s hs
  refine ⟨a,u,v,ha,hu,hv,?_⟩
  rw [radius,Film.margin,←h1,←h2,←h3]
  constructor <;> linarith only [series V w D (Q+a) Q u v,series V w D (Q-a) Q (-u) (-v)]

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.series
#print axioms Kasumi.Impact.Atlas.Calorimetry.weighted
#print axioms Kasumi.Impact.Atlas.Calorimetry.simultaneous
#print axioms Kasumi.Impact.Atlas.Calorimetry.opposite
