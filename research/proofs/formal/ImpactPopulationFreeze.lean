import ImpactPopulationFormula

/-! Sharp removal of adaptivity. A successful branch yields a fixed affine identity on the whole calibrated family. Values replace full local germs at queried sites. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

variable (P : Protocol E) (s : Gauge E)

def Frozen (P : Protocol E) (s : Gauge E) :=
  ∀ G H, observable E G → observable E H →
    (∀ j ∈ windows P, display j G = display j H) →
    (∀ x ∈ probes P, G x = H x) → display s G = display s H

theorem fixed_formula :
    solvable P s ↔ ∃ (c : Index P → ℝ) (b : ℝ),
      ∀ G, observable E G → display s G = b + calibration P s c G := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,_,fun _ hg => sub_eq_iff_eq_add.mp (calibration_formula P s (extended hg) hc)⟩
  · rintro ⟨c,b,h⟩
    apply (identifiable P s).mp
    intro G hg he
    obtain ⟨hw,hp⟩ := (replies_match P G).mp he
    rw [h G hg,h E.F (base_observable E)]
    have huw (i : Index P) := hw _ (List.get_mem (windows P) i)
    have hup (x) (hx : x ∈ sites P) := (hp x ((site_iff P).mp hx).1).eq_of_nhds
    simp only [calibration,huw]
    rw [Finset.sum_congr (s₁ := sites P) (s₂ := sites P) rfl (fun x hx =>
      congrArg (fun z => z * (discrepancy P c ⬝ᵥ atom P s x)) (hup x hx))]

theorem frozen_iff : Frozen P s ↔ solvable P s := by
  constructor
  · intro h
    apply (identifiable P s).mp
    intro G hg he
    obtain ⟨hw,hp⟩ := (replies_match P G).mp he
    exact h G E.F hg (base_observable E) hw (fun x hx => (hp x hx).eq_of_nhds)
  · intro h G H hg hh hw hp
    obtain ⟨c,b,hc⟩ := (fixed_formula P s).mp h
    rw [hc _ hg,hc _ hh]
    have huw (i : Index P) := hw _ (List.get_mem (windows P) i)
    simp only [calibration,huw]
    have eq : (∑ x ∈ sites P, G x * (discrepancy P c ⬝ᵥ atom P s x)) =
        ∑ x ∈ sites P, H x * (discrepancy P c ⬝ᵥ atom P s x) :=
      Finset.sum_congr rfl fun x hx => by rw [hp x ((site_iff P).mp hx).1]
    rw [eq]

theorem equivalence :
    (∀ G, observable E G → logbook P G = logbook P E.F → display s G = display s E.F) ↔
    Frozen P s :=
  (identifiable P s).trans (frozen_iff P s).symm

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.fixed_formula
#print axioms Kasumi.Impact.Atlas.Calorimetry.frozen_iff
#print axioms Kasumi.Impact.Atlas.Calorimetry.equivalence
