import ImpactRangePin

/-! Sharp dichotomy for data of arbitrary cardinality. Even fixing germs on the entire closure does not change the answer. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Realization
open Coupled MeasureTheory Set Filter
open scoped Topology

open Cylinder
open Crossing (Profile Params)
open Rail (Rig Drive)
open Rim (Arc)

variable {f g : Profile} {S : Set ℝ} {μ : Measure ℝ} {h : ℝ}


def Multiplicity (μ : Measure ℝ) (S : Set ℝ) (f : Profile) (h : ℝ) :=
  if μ (closure S)ᶜ = 0 then h = mass μ S f else mass μ S f < h

theorem mass_necessary (hg : Integrable g.u μ) (hp : Preserves S f g) :
    Multiplicity μ S f (∫ x, g.u x ∂μ) := by
  rw [Multiplicity,←mass_fixed hp]
  split
  · exact (full_mass hg ‹_›).symm
  exact strict_mass hg (pos_of_ne_zero ‹_›)

theorem mass_sufficient (hf : Integrable f.u μ) (hm : Multiplicity μ S f h) :
    ∃ g : Profile, Preserves (closure S) f g ∧ Integrable g.u μ ∧ (∫ x, g.u x ∂μ) = h := by
  unfold Multiplicity at hm
  split at hm
  · exact ⟨f,fun _ _ => EventuallyEq.rfl,hf,(full_mass hf ‹_›).symm.trans hm.symm⟩
  exact pin hf (pos_of_ne_zero ‹_›) hm

theorem image (hf : Integrable f.u μ) :
    (∃ g : Profile, Preserves S f g ∧ Integrable g.u μ ∧ (∫ x, g.u x ∂μ) = h) ↔
      Multiplicity μ S f h := by
  constructor
  · rintro ⟨_,hp,hg,rfl⟩
    exact mass_necessary hg hp
  intro hm
  obtain ⟨g,hp,hg,he⟩ := mass_sufficient hf hm
  exact ⟨g,fun x hx => hp x (subset_closure hx),hg,he⟩

theorem sparse (hf : Integrable f.u μ) (hm : 0 < μ univ)
    (hs : μ (closure S) = 0) :
    (∃ g : Profile, Preserves S f g ∧ Integrable g.u μ ∧ (∫ x, g.u x ∂μ) = h) ↔
      0 < h := by
  have ha : μ (closure S)ᶜ ≠ 0 := by
    intro h
    have hi := measure_union_le (μ:=μ) (closure S) (closure S)ᶜ
    rw [union_compl_self,hs,h,add_zero] at hi
    exact (not_le.mpr hm) hi
  rw [image hf,Multiplicity,if_neg ha,mass,Measure.restrict_eq_zero.mpr hs,integral_zero_measure]

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.mass_necessary
#print axioms Kasumi.Impact.Atlas.Realization.mass_sufficient
#print axioms Kasumi.Impact.Atlas.Realization.image
#print axioms Kasumi.Impact.Atlas.Realization.sparse
