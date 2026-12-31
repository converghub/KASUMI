import ImpactPopulationSpectrum

/-! Sharp local risk of a protocol under arbitrary shared sensor and ledger errors. The upper estimator uses only the frozen design, finite scalar probes and an observed intercept. -/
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

def rateOK (c : Index P → ℝ) :=
  Observation.Balanced (panel P s) (discrepancy P c) (unresolved P)

theorem optimum (h : solvable P s) :
    ∃ c, rateOK P s c ∧
      (∀ b, rateOK P s b → charge B z c ≤ charge B z b) ∧
      (∀ ε, certified P s B z c ε (ε*charge B z c)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ico (0:ℝ) δ,
        feasible P s B z ε = band s (charge B z c) ε := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc,hp,hl⟩ := Price.sharp (responseMap P s) (desired P s) B z
    ⟨b,(cancels P s b).mp hb⟩
  obtain ⟨δ,hδ,hf⟩ := fills P s B z (fee_nonneg _) hp
  exact ⟨c,(cancels P s c).mpr hc,fun i hi => (hl _).mp
    ⟨i,(cancels P s i).mp hi,le_rfl⟩,global_bound P s B z hc,δ,hδ,
      fun ε he => Subset.antisymm (contained P s B z hc ε) (hf ε he)⟩

def adaptive (decoder : List Answer → ℝ) (ε r : ℝ) :=
  ∀ G, observable E G → ∀ e, ‖e‖ ≤ ε →
    |decoder (recording P B G e) - wanted s z G e| ≤ r

theorem endpoint_bound {ε u r m : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u)
    (h : ∀ y ∈ band s u ε, |m-y| ≤ r) : |m - display s E.F| + ε*u ≤ r := by
  have ho : display s E.F - ε*u ≤ display s E.F + ε*u :=
    (sub_le_self _ (mul_nonneg hε hu)).trans (le_add_of_nonneg_right (mul_nonneg hε hu))
  have hl := (abs_le.mp (h _ (left_mem_Icc.mpr ho))).2
  have hr := (abs_le.mp (h _ (right_mem_Icc.mpr ho))).1
  rw [←le_sub_iff_add_le,abs_le]
  constructor <;> linarith only [hl,hr]

theorem adaptive_floor {ε u r : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u)
    (hf : band s u ε ⊆ feasible P s B z ε) {f : List Answer → ℝ}
    (ha : adaptive P s B z f ε r) : |f (logbook P E.F) - display s E.F| + ε*u ≤ r := by
  apply endpoint_bound s hε hu
  intro y hy
  have h := hf hy
  obtain ⟨G,e,hg,he,hh,rfl⟩ := h
  rw [←hh]
  exact ha G hg e he

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.optimum
#print axioms Kasumi.Impact.Atlas.Calorimetry.endpoint_bound
#print axioms Kasumi.Impact.Atlas.Calorimetry.adaptive_floor
