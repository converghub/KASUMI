import ImpactDiffuseFrontShearIsochore
import ImpactDiffuseFrontShearQuadrature

/-!
The n interior sites are distinct and avoid both the mixed state and the calibration anchor.
Each reading is only a temperature, divided by the known temperature jump. No level of the
energy or constitutive germ is read.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Finset

variable (D : Regime) (G : Plane → ℝ) (y : ℝ) (n : ℕ) (i : ℕ)

def spacing := width D y / (n+1 : ℝ)
def knot := ent D false y + i*spacing D y n
def sampleSite := isochore D (knot D y n (i+1))
def sampleValue := tval G (sampleSite D y n i) / D.gain

theorem spacing_pos : 0 < spacing D y n := div_pos (width_pos D y) (by positivity)

theorem first_knot : knot D y n 0 = ent D false y := by simp [knot]

theorem final_knot : knot D y n (n+1) = stopEntropy D := by
  rw [knot,spacing,Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity),width,
    add_sub_cancel]

theorem next_knot : knot D y n (i+1) - knot D y n i = spacing D y n := by
  simp [knot]
  ring

theorem distinct_knots : StrictMono (knot D y n) :=
  strictMono_nat_of_lt_succ (fun j => sub_pos.mp
    ((next_knot D y n j).symm ▸ spacing_pos D y n))

theorem interior_site (hi : i < n) :
    sampleSite D y n i 0 = D.r⁻¹ ∧
    ent D false y < sampleSite D y n i 1 ∧ sampleSite D y n i 1 < stopEntropy D := by
  refine ⟨rfl,?_,?_⟩
  · rw [←first_knot D y n]
    exact distinct_knots D y n (Nat.succ_pos i)
  rw [←final_knot D y n]
  exact distinct_knots D y n (Nat.succ_lt_succ hi)

theorem distinct_sites : Function.Injective (sampleSite D y n) := by
  intro i j he
  exact Nat.succ.inj ((distinct_knots D y n).injective
    (congrArg (fun p : Plane => p 1) he : knot D y n (i+1) = knot D y n (j+1)))

def Samples (q : ℕ → ℝ) (η : ℝ) := ∀ i < n, |q i - sampleValue D G y n i| ≤ η

theorem physical_samples (q : ℕ → ℝ) (η : ℝ)
    (h : ∀ i < n, |q i - tval G (sampleSite D y n i)| ≤ D.gain*η) :
    Samples D G y n (fun i => q i / D.gain) η := by
  intro j hj
  rw [sampleValue,div_sub_div_same,abs_div,abs_of_pos D.gain_pos,
    div_le_iff₀ D.gain_pos,mul_comm η]
  exact h j hj

theorem exact_samples : Samples D G y n (sampleValue D G y n) 0 := by
  intro j _
  simp

theorem sample_interval (hg : Common D.toMedium G) (hi : i < n) :
    sampleValue D G y n i ∈ Ioo (0:ℝ) 1 := by
  have h := (interior_site D y n i hi).2.2
  exact ⟨temp_positive hg _,(increasing_temperature hg h).trans_eq (temp_anchor hg)⟩

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.spacing_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.first_knot
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.final_knot
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.next_knot
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.distinct_knots
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.interior_site
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.distinct_sites
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.physical_samples
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.exact_samples
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.sample_interval
