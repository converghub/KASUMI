import ImpactArcObserverConstraint

/-! Four records total suffice after arbitrary independent bounded errors and adaptive stopping. A retained record is either one material germ or one signed scalar with its window. This is compression of constraints after the run, with both fixed end stations always available. -/
noncomputable section
namespace Kasumi.Impact.Atlas.ArcObserver
open Coupled MeasureTheory Set Filter PhaseAffine
open scoped Topology

open Kasumi.Impact.Envelope
open Crossing (Profile)
open Curved (shock)
open Rail (Rig layers)
open Rail.Stability
open Rail.Window (MaterialConditions)
open Reinforced (Material)
open Calorimetry

variable {r : Rig} {w : ℝ} {S : Material}

open Rail.Window (boundary)
open Reinforced (experiment)
variable (f : Profile) (c : Rim.Arc) (h : MaterialConditions r w S) (v : Models r)

open Envelope.Observation (moment residual_eval)
variable (P : Protocol (scene f c h v)) (s : Gauge (scene f c h v))

variable (e : Stream) {ε q : ℝ} {A B : Set Plane}
variable {Z Y : Set (Report (scene f c h v))}

def compressed (ε : ℝ) (A : Set Plane) (Z : Set (Report (scene f c h v))) (W : Set ℝ) :=
  ∃ T ⊆ A, ∃ Y ⊆ Z, T.ncard + Y.ncard ≤ 4 ∧
    W = compatibleRates f c h v ε T Y

theorem four_combined (ha : A.Finite) (hs : A ⊆ positive) (hz : Z.Finite)
    (hf : (compatibleRates f c h v ε A Z).Nonempty) :
    compressed f c h v ε A Z (compatibleRates f c h v ε A Z) := by
  by_cases hp : hidden r ∈ A
  · obtain ⟨q,hq⟩ := hf
    have hv := hq.1
    rw [at_point v hp,mem_singleton_iff] at hv
    have ht : {hidden r} ⊆ A := singleton_subset_iff.mpr hp
    refine ⟨_,ht,∅,empty_subset _,by simp,Set.Subset.antisymm
      (retain f c h v ht (empty_subset _)) ?_⟩
    intro t ht
    have hh := ht.1
    rw [at_point v (mem_singleton _),mem_singleton_iff,←hv] at hh
    exact hh.symm ▸ hq
  obtain ⟨l,u,hr,hl,hu⟩ := sources v ha.isCompact hs hp
  obtain ⟨L,hL,Y,hY,h₁,lo⟩ := select_lower f c h v (ε := ε) hz hl
  obtain ⟨U,hU,W,hW,h₂,hi⟩ := select_upper f c h v (ε := ε) hz hu
  have hT := union_subset hL hU
  have hZ := union_subset hY hW
  refine ⟨_,hT,_,hZ,?_,Set.Subset.antisymm (retain f c h v hT hZ) ?_⟩
  · have h₃ := Set.ncard_union_le L U
    have h₄ := Set.ncard_union_le Y W
    omega
  intro t ht
  have hb := lo t (retain f c h v subset_union_left subset_union_left ht)
  have hc := hi t (retain f c h v subset_union_right subset_union_right ht)
  exact filter_record f c h v hf (by rw [hr]; exact ⟨hb.1,hc.1⟩) hb.2 hc.2

theorem four_noisy (he : bounded ε e) (hs : scanned f c h v P e ⊆ positive) :
    compressed f c h v ε (scanned f c h v P e) (received f c h v P e)
      (feasibleRates f c h v P e ε) := by
  have hε := (abs_nonneg _).trans (he 0)
  rw [read_iff f c h v P e hε]
  apply four_combined f c h v (scanned_finite f c h v P e) hs (received_finite f c h v P e)
  rw [←read_iff f c h v P e hε]
  exact ⟨_,nominal f c h v P e he⟩

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.four_combined
#print axioms Kasumi.Impact.Atlas.ArcObserver.four_noisy
