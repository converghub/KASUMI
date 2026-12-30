import ImpactPopulationCost
import ImpactPopulationMinimax

/-! The full conditional set in the two-bound error model. The first free coordinate is realised by actual coupled material laws. The other two range over the supplied error certificate. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

open Control Film

variable (V : Region E)

open Kasumi.Impact.Price (charge peak exactOn fee_nonneg)
variable (P : Protocol E) {N : Type} [Fintype N]
variable (B : (N → ℝ) →ₗ[ℝ] Index P → ℝ)
variable {r s ε D : ℝ}

def posterior (D r s ε : ℝ) :=
  {m | ∃ G e x y z, observable E G ∧ ‖e‖ ≤ ε ∧
    recording P B G e = logbook P E.F ∧ CoupledErrors D r s x y z ∧
    flowTable V G x y z = m}

def surround (D Q h r s : ℝ) :=
  {m | ∃ a u v, |a| ≤ h ∧ |u| ≤ r ∧ |v| ≤ s ∧ entries V D (Q+a) u v = m}

theorem posterior_eq {k : ℝ} (he : feasible P (capture V) B 0 ε = band (capture V) k ε)
    (D r s : ℝ) :
    posterior V P B D r s ε =
      surround V D (display (capture V) E.F) (ε*k) r s := by
  ext m
  constructor
  · rintro ⟨G,e,x,y,z,hg,hn,hp,hxyz,rfl⟩
    obtain ⟨u,v,hu,hv,rfl,rfl,rfl⟩ := error_coordinates.mp hxyz
    have hb : display (capture V) G ∈ band (capture V) k ε :=
      he ▸ (show display (capture V) G ∈ feasible P (capture V) B 0 ε from
        ⟨G,e,hg,hn,hp,by simp [wanted]⟩)
    refine ⟨display (capture V) G - display (capture V) E.F,u,v,?_,hu,hv,?_⟩
    · rw [abs_le]
      constructor <;> linarith only [hb.1,hb.2]
    rw [add_sub_cancel,restore V hg]
  rintro ⟨a,u,v,ha,hu,hv,rfl⟩
  have hx : display (capture V) E.F+a ∈ feasible P (capture V) B 0 ε := by
    rw [he]
    rw [abs_le] at ha
    constructor <;> linarith only [ha.1,ha.2]
  obtain ⟨G,e,hg,hn,hp,hy⟩ := hx
  simp only [wanted,LinearMap.zero_apply,add_zero] at hy
  refine ⟨G,e,D+u,v-u,-v,hg,hn,hp,error_coordinates.mpr ⟨u,v,hu,hv,rfl,rfl,rfl⟩,?_⟩
  rw [restore V hg,hy]

theorem exact_set (hs : solvable P (capture V)) (D r s : ℝ) :
    ∃ c, rateOK P (capture V) c ∧
      (∀ ε, certified P (capture V) B 0 c ε (ε * charge B 0 c)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ico (0:ℝ) δ, posterior V P B D r s ε =
        surround V D (display (capture V) E.F) (ε * charge B 0 c) r s := by
  obtain ⟨c,hc,_,ha,δ,hδ,hf⟩ := optimum P (capture V) B 0 hs
  exact ⟨c,hc,ha,δ,hδ,fun ε he => posterior_eq V P B (hf ε he) D r s⟩

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.posterior_eq
#print axioms Kasumi.Impact.Atlas.Calorimetry.exact_set
