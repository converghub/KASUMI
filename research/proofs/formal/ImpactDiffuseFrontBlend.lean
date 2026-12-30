import ImpactDiffuseFrontPoint

/-!
Disjoint smooth perturbations give a full neighborhood of simultaneously realizable
amplitudes. Each germ of the sum is either unchanged or is the germ of one perturbed material.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Observation

variable {n : ℕ} (q : Fin n → Plane) (H : Fin n → Plane → ℝ)
variable (u : Fin n → ℝ) {V : Set Plane}

def offset := ∑ i, u i • H i

theorem offset_probe (hh : ∀ i, Observation.Probe V (H i)) : Observation.Probe V (offset H u) :=
  (tests V).sum_mem fun i _ => (tests V).smul_mem (u i) (hh i)

theorem offset_moment {ι : Type} (M : ι → Measure Plane) [∀ i, IsFiniteMeasure (M i)]
    (hh : ∀ i, Observation.Probe V (H i)) (hz : ∀ i j, moment M (H i) j = 0) :
    moment M (offset H u) = 0 := by
  let g (i : Fin n) : tests V := ⟨H i,hh i⟩
  have he (i : Fin n) : sense M V (g i) = 0 := funext (hz i)
  have hu : offset H u = (∑ i, u i • g i).val := by
    simp [offset,Submodule.coe_sum,g]
  rw [hu]
  change sense M V (∑ i, u i • g i) = 0
  rw [map_sum]
  simp [he]

theorem localized_germ {x : Plane} (i : Fin n)
    (hs : ∀ j, tsupport (H j) ⊆ chamber q j) (hx : x ∈ chamber q i) :
    offset H u =ᶠ[𝓝 x] (u i • H i) := by
  have hh : ∀ᶠ p in 𝓝 x, ∀ j, j ≠ i → H j p = 0 := by
    apply eventually_all.mpr
    intro j
    by_cases he : j = i
    · exact Eventually.of_forall fun _ h => (h he).elim
    have hm : x ∉ tsupport (H j) := fun h =>
      disjoint_left.mp (separated q he) (hs j h) hx
    exact (not_mem_tsupport_iff_eventuallyEq.mp hm).mono fun _ h _ => h
  filter_upwards [hh] with p hp
  rw [offset,Finset.sum_apply,Finset.sum_eq_single i]
  · exact fun j _ hj => by simp [hp j hj]
  simp

theorem unperturbed_germ {x : Plane} (hx : ∀ i, x ∉ tsupport (H i)) :
    offset H u =ᶠ[𝓝 x] 0 := by
  have hh : ∀ᶠ p in 𝓝 x, ∀ i, H i p = 0 :=
    eventually_all.mpr fun i => not_mem_tsupport_iff_eventuallyEq.mp (hx i)
  filter_upwards [hh] with p hp
  simp [offset,Finset.sum_apply,hp]

theorem superpose (D : Regime) (hs : ∀ j, tsupport (H j) ⊆ chamber q j)
    (ht : ∀ i x, x ∈ positive → TightAt 0 cone (vary (energy D) (H i) (u i)) x) :
    ∀ x ∈ positive, TightAt 0 cone (vary (energy D) (offset H u) 1) x := by
  intro x hx
  by_cases h : ∀ i, x ∉ tsupport (H i)
  · apply tight_congr (tight D x hx)
    filter_upwards [unperturbed_germ H u h] with p hp
    simp [vary,hp]
  obtain ⟨i,hi⟩ := not_forall.mp h
  apply tight_congr (ht i x hx)
  filter_upwards [localized_germ q H u i hs (hs i (not_not.mp hi))] with p hp
  simp [vary,hp]

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.offset_probe
#print axioms Kasumi.Impact.Atlas.DiffuseFront.offset_moment
#print axioms Kasumi.Impact.Atlas.DiffuseFront.localized_germ
#print axioms Kasumi.Impact.Atlas.DiffuseFront.unperturbed_germ
#print axioms Kasumi.Impact.Atlas.DiffuseFront.superpose
