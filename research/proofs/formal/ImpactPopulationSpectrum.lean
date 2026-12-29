import ImpactPopulationTranscript

/-! For any realised branch the small-noise spectrum is a closed interval with both endpoints realised by genuine material laws and correlated noise. -/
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

variable {c : Index P → ℝ} {r ε : ℝ}

def band (s : Gauge E) (r ε : ℝ) := Icc (display s E.F - ε*r) (display s E.F + ε*r)

theorem contained (hc : exactOn (responseMap P s) (desired P s) c) (ε : ℝ) :
    feasible P s B z ε ⊆ band s (charge B z c) ε := by
  rintro _ ⟨G,e,hg,he,hr,rfl⟩
  obtain ⟨hi,hp⟩ := (record_iff P B _ _).mp hr
  have hb := global_bound P s B z hc ε G hg e he
  have heq : decode P s c (instruments P E.F) G = display s E.F := by
    rw [eq_decode P s (base_observable E) ((cancels P s _).mpr hc)]
    unfold decode
    congr 1
    exact Finset.sum_congr rfl fun x hx => by
      rw [(hp x ((site_iff P).mp hx).1).eq_of_nhds]
  rw [hi,heq,abs_le] at hb
  constructor <;> linarith only [hb.1,hb.2]

theorem fills (hr : 0 ≤ r) (ha : peak (responseMap P s) (desired P s) B z r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ico (0:ℝ) δ, band s r ε ⊆ feasible P s B z ε := by
  obtain ⟨δ,hδ,ht⟩ := Metric.mem_nhds_iff.mp (saturation P s B z ha)
  refine ⟨δ,hδ,fun ε hε x hx => ?_⟩
  obtain ⟨h₀,h₁⟩ := hε
  have ha' : ∃ a, |a| ≤ ε ∧ display s E.F - a*r = x := by
    rcases hr.eq_or_lt with hr|hr
    · refine ⟨0,by simpa using h₀,?_⟩
      simpa [band,←hr,eq_comm] using hx
    refine ⟨(display s E.F-x)/r,?_,?_⟩
    · rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,abs_le]
      constructor <;> linarith only [hx.1,hx.2]
    rw [div_mul_cancel₀ _ hr.ne',sub_sub_cancel]
  obtain ⟨a,he,hx⟩ := ha'
  obtain ⟨G,e,hg,hn,hw,_,_,hu⟩ := ht (show a ∈ Metric.ball (0:ℝ) δ by
    simpa [Metric.mem_ball,Real.dist_eq] using he.trans_lt h₁)
  exact ⟨G,e,hg,hn.trans he,hw,hu.trans hx⟩

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.contained
#print axioms Kasumi.Impact.Atlas.Calorimetry.fills
