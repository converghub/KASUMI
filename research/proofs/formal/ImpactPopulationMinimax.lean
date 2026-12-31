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

theorem minimax (hs : solvable P s) :
    ∃ c, rateOK P s c ∧
      (∀ ε, frozenRisk P s B z (decode P s c) ε (ε * charge B z c)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ico (0:ℝ) δ, ∀ r,
        ((∃ d, usesSites P d ∧ frozenRisk P s B z d ε r) ↔ ε * charge B z c ≤ r) ∧
        ∀ f, adaptive P s B z f ε r →
          |f (logbook P E.F) - display s E.F| + ε * charge B z c ≤ r := by
  obtain ⟨c,hc,_,hu,δ,hδ,hf⟩ := optimum P s B z hs
  refine ⟨c,hc,hu,δ,hδ,fun ε he r => ⟨⟨?_,?_⟩,fun f ha =>
    adaptive_floor P s B z he.1 (fee_nonneg _) (hf ε he).ge ha⟩⟩
  · rintro ⟨d,hd,ha⟩
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans
      (risk_floor P s B z he.1 (fee_nonneg _) (hf ε he).ge hd ha)
  intro hr
  exact ⟨_,uses_finitely P s c,fun G hg e hk => (hu ε G hg e hk).trans hr⟩

theorem persistent_floor (hn : ¬solvable P s) :
    ∃ u : ℝ, 0 < u ∧ ∀ ε ≥ (0:ℝ), band s u 1 ⊆ feasible P s B z ε := by
  obtain ⟨d,hd,ht⟩ := common_record P s hn
  refine ⟨d/2,half_pos hd,fun ε he y hy => ?_⟩
  obtain ⟨G,hg,hk,ho,_⟩ := ht (y - display s E.F)
    ⟨by linarith only [hd,hy.1],by linarith only [hd,hy.2]⟩
  refine ⟨G,0,ho,by simpa using he,?_,?_⟩
  · obtain ⟨hw,hp⟩ := (replies_match P G).mp hg
    rw [record_iff,readout,map_zero,add_zero]
    exact ⟨funext fun i => hw _ (List.get_mem _ _),hp⟩
  rw [wanted,hk,map_zero]
  ring

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.uses_finitely
#print axioms Kasumi.Impact.Atlas.Calorimetry.risk_floor
#print axioms Kasumi.Impact.Atlas.Calorimetry.minimax
#print axioms Kasumi.Impact.Atlas.Calorimetry.persistent_floor
