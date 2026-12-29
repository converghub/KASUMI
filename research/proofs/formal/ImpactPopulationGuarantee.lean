import ImpactPopulationDifferential
import ImpactPopulationNoise

/-! Joint target and instrument uncertainty. The same cube coordinates can perturb any number of sensors and add signed ledger errors to the target. -/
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

def readout (P : Protocol E) (B : (N → ℝ) →ₗ[ℝ] Index P → ℝ)
    (G : Plane → ℝ) (e : N → ℝ) := instruments P G + B e

def wanted (s : Gauge E) (z : (N → ℝ) →ₗ[ℝ] ℝ) (G : Plane → ℝ) (e : N → ℝ) :=
  display s G + z e

def recording (P : Protocol E) (B : (N → ℝ) →ₗ[ℝ] Index P → ℝ)
    (G : Plane → ℝ) (e : N → ℝ) := noisy P G (stream P (B e))

def certified (c : Index P → ℝ) (ε r : ℝ) :=
  ∀ G, observable E G → ∀ e, ‖e‖ ≤ ε →
    |decode P s c (readout P B G e) G - wanted s z G e| ≤ r

omit [Fintype N] in
theorem remainder {c : Index P → ℝ} (hc : exactOn (responseMap P s) (desired P s) c)
    (hg : observable E G) (e : N → ℝ) :
    decode P s c (readout P B G e) G - wanted s z G e = Price.gap B z c e := by
  rw [wanted,eq_decode P s hg ((cancels P s c).mpr hc),Price.gap_eq]
  simp only [decode,readout,Pi.add_apply,mul_add,Finset.sum_add_distrib,dotProduct]
  ring

theorem global_bound {c : Index P → ℝ} (hc : exactOn (responseMap P s) (desired P s) c)
    (ε : ℝ) : certified P s B z c ε (ε * charge B z c) := by
  intro G hg e he
  rw [remainder P s B z hc hg,mul_comm ε]
  exact (Price.scaled _ _).trans (mul_le_mul_of_nonneg_left he (fee_nonneg _))

def crowded (r ε : ℝ) :=
  ∃ G e, observable E G ∧ ‖e‖ ≤ |ε| ∧
    recording P B G e = logbook P E.F ∧
    readout P B G e = instruments P E.F ∧
    (∀ x ∈ probes P, G =ᶠ[𝓝 x] E.F) ∧ wanted s z G e = display s E.F - ε*r

theorem saturation {r : ℝ} (hr : peak (responseMap P s) (desired P s) B z r) :
    ∀ᶠ ε in 𝓝 (0:ℝ), crowded P s B z r ε := by
  obtain ⟨g,ξ,he,hn,hx⟩ := hr
  filter_upwards [variation P s g] with a ha
  obtain ⟨ho,hp,hi,ht⟩ := ha
  have hread : readout P B (vary E.F g.val a) (a • ξ) = instruments P E.F := by
    rw [readout,hi,map_smul,he,sub_add_cancel]
  refine ⟨_,a • ξ,ho,?_,same_path P _ _ ?_ hp,hread,hp,?_⟩
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hn
  · intro i
    rw [stream_index]
    exact congrFun hread i
  rw [wanted,ht,map_smul,smul_eq_mul,←hx]
  ring

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.remainder
#print axioms Kasumi.Impact.Atlas.Calorimetry.global_bound
#print axioms Kasumi.Impact.Atlas.Calorimetry.saturation
