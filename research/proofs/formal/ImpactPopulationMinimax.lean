import ImpactPopulationOptimal

/-! An exact dichotomy for noisy heat recovery. At small noise a finite scalar decoder either attains the sharp first-order radius exactly, or every adaptive decoder has a strictly positive error floor. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

variable (P : Protocol E) (s : Gauge E)

open Kasumi.Impact.Price (charge peak exactOn fee_nonneg)
variable {N : Type} [Fintype N]

variable (B : (N → ℝ) →ₗ[ℝ] Index P → ℝ) (z : (N → ℝ) →ₗ[ℝ] ℝ)

def frozenRisk (d : (Index P → ℝ) → (Plane → ℝ) → ℝ) (ε r : ℝ) :=
  ∀ G, observable E G → ∀ e, ‖e‖ ≤ ε →
    |d (readout P B G e) G - wanted s z G e| ≤ r

def usesSites (d : (Index P → ℝ) → (Plane → ℝ) → ℝ) :=
  ∀ a G H, (∀ x ∈ sites P, G x = H x) → d a G = d a H

theorem uses_finitely (c : Index P → ℝ) : usesSites P (decode P s c) := by
  intro a G H h
  unfold decode
  congr 1
  exact Finset.sum_congr rfl fun x hx => by rw [h x hx]

theorem risk_floor {ε u r : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u)
    (hf : band s u ε ⊆ feasible P s B z ε)
    {d : (Index P → ℝ) → (Plane → ℝ) → ℝ} (hd : usesSites P d)
    (ha : frozenRisk P s B z d ε r) :
    |d (instruments P E.F) E.F - display s E.F| + ε*u ≤ r := by
  have h (y) (hy : y ∈ band s u ε) : |d (instruments P E.F) E.F - y| ≤ r := by
    have ha' := hf hy
    obtain ⟨G,e,hg,he,hh,rfl⟩ := ha'
    obtain ⟨hi,hp⟩ := (record_iff P B _ _).mp hh
    have hv := ha G hg e he
    rw [hi,hd _ G E.F (fun x hx =>
      (hp x ((site_iff P).mp hx).1).eq_of_nhds)] at hv
    exact hv
  exact endpoint_bound s hε hu h

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.uses_finitely
#print axioms Kasumi.Impact.Atlas.Calorimetry.risk_floor
