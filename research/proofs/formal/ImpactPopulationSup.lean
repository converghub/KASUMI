import ImpactPopulationRadius

/-! All components together. The minimum worst absolute component error is the larger of the caloric uncertainty and the sum of the two trajectory radii. One centre preserves the measured balance. -/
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

def encloses (T : Set Table) (y : Table) (d : ℝ) :=
  ∀ t ∈ T, ∀ i, |y i - t i| ≤ d

theorem components (D Q : ℝ) (hh : 0 ≤ h) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (y : Table) (d : ℝ) :
    encloses (surround V D Q h r s) y d ↔
    ∀ i, |y i - entries V D Q 0 0 i| + widths h r s i ≤ d := by
  have h₁ (i : Fin 9) : radius (Pi.single i 1) h r s = widths h r s i := by
    fin_cases i <;> simp +decide [radius,widths,Film.margin,Pi.single_apply]
  have hw (i : Fin 9) := weighted_iff V D Q (Pi.single i 1) hh hr hs (y i) d
  simp only [covers,single_dotProduct,one_mul,h₁] at hw
  exact ⟨fun h i => (hw i).mp (fun x hx => h _ hx i),
    fun h x hx i => (hw i).mpr (h i) x hx⟩

theorem best (D Q : ℝ) (hh : 0 ≤ h) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let T := surround V D Q h r s
    encloses T (entries V D Q 0 0) (max h (r+s)) ∧
    ∀ d, (∃ y, encloses T y d) ↔ max h (r+s) ≤ d := by
  intro T
  have hu : encloses T (entries V D Q 0 0) (max h (r+s)) := by
    apply (components V D Q hh hr hs _ _).mpr
    intro i
    have hz : 0 ≤ max h (r+s) := hh.trans (le_max_left _ _)
    have hi := le_max_right h (r+s)
    have hj := le_max_left h (r+s)
    simp only [sub_self,abs_zero,zero_add]
    fin_cases i
    · exact hj
    · exact hz
    · exact hz
    · exact hz
    · exact hz
    · exact (le_add_of_nonneg_right hs).trans hi
    · exact hi
    · exact (le_add_of_nonneg_left hr).trans hi
    exact hj
  refine ⟨hu,fun d => ⟨?_,fun hd => ⟨_,fun x hx i => (hu x hx i).trans hd⟩⟩⟩
  rintro ⟨y,hy⟩
  have he := (components V D Q hh hr hs y d).mp hy
  have hle (i) := (le_add_of_nonneg_left (abs_nonneg _)).trans (he i)
  exact max_le (hle 0) (hle 6)

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.components
#print axioms Kasumi.Impact.Atlas.Calorimetry.best
