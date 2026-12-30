import ImpactCylinderRimCross

/-! A positive auxiliary test can be added to any nonnegative test. Its
coefficient prescribes the sign of the detected power, even when the
power density changes sign or the first test is symmetric. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

theorem power_combination {S : Sheet} (E : Energy S) {φ ψ : Scalar} (hφ : Test φ)
    (hψ : Test ψ) (a : ℝ) :
    pairing S (energyFlow E) (φ + (fun _ => a) * ψ) =
      pairing S (energyFlow E) φ + a * pairing S (energyFlow E) ψ := by
  have h : Test (φ + (fun _ => a) * ψ) :=
    ⟨hφ.smooth.add (contDiff_const.mul hψ.smooth),hφ.cpt.add hψ.cpt.mul_left⟩
  rw [power_work _ h,power_work _ hφ,power_work _ hψ]
  have ha (χ : Scalar) (ht : Test χ) :=
    area_able (graph S) (nice (power_continuous E)) (nice ht.smooth.continuous) ht.cpt
  simp only [area,Pi.add_apply,Pi.mul_apply,mul_add,mul_left_comm _ a]
  erw [integral_add (ha φ hφ) ((ha ψ hψ).const_mul a),integral_const_mul]

theorem simultaneous_probe {S : Sheet} (E : Energy S) {A : Set X} (ho : IsOpen A)
    {φ : Scalar} (hφ : Test φ) (hn : 0 ≤ φ) (hs : tsupport φ ⊆ A)
    (z : Vec) (hz : face (graph S) z ∈ A) (hp : Surface.power E z ≠ 0) :
    ∃ χ, Test χ ∧ φ ≤ χ ∧ 0 ≤ χ ∧ tsupport χ ⊆ A ∧ 1 ≤ χ (face (graph S) z) ∧
      0 < Surface.power E z * pairing S (energyFlow E) χ := by
  obtain ⟨ψ,hψ,hm,he,hk,ht⟩ := power_probe E z hp ho hz
  let B := Surface.power E z * pairing S (energyFlow E) φ
  let H := Surface.power E z * pairing S (energyFlow E) ψ
  let a := 1 + |B| / H
  have ha : 1 ≤ a := le_add_of_nonneg_right (div_nonneg (abs_nonneg B) ht.le)
  let u : Scalar := (fun _ => a) * ψ
  have hu : 0 ≤ u := fun x => mul_nonneg (zero_le_one.trans ha) (hm x)
  have hl : φ ≤ φ + u := le_add_of_nonneg_right hu
  refine ⟨φ+u,⟨hφ.smooth.add (contDiff_const.mul hψ.smooth),hφ.cpt.add hψ.cpt.mul_left⟩,
    hl,hn.trans hl,?_,?_,?_⟩
  · have h : tsupport (φ + u) ⊆ tsupport φ ∪ tsupport u := by
      rw [tsupport,tsupport,tsupport,← closure_union]
      exact closure_mono (Function.support_add _ _)
    exact h.trans (union_subset hs (tsupport_mul_subset_right.trans hk))
  · change (1:ℝ) ≤ φ _ + a * ψ _
    rw [he,mul_one]
    exact ha.trans (le_add_of_nonneg_left (hn _))
  rw [power_combination E hφ hψ a,mul_add,mul_left_comm _ a]
  change 0 < B + (1 + |B| / H) * H
  rw [add_mul,div_mul_cancel₀ _ ht.ne',one_mul]
  linarith only [show 0 < H from ht,neg_le_abs B]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.power_combination
#print axioms Kasumi.Impact.Atlas.Cylinder.simultaneous_probe
