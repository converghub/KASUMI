import medium_mixed_panel
import medium_invariant
import medium_probe_range

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

def trioUp : Trio →L[ℝ] Ocean :=
  oceanEmbed.comp (ContinuousLinearMap.fst ℝ Duo ℝ) +
    (ContinuousLinearMap.snd ℝ Duo ℝ).smulRight streamAll

def trioDown : Ocean →L[ℝ] Trio := streamPick.prod (innerSL ℝ (oceanMode 2))

theorem trio_inverse (v : Trio) : trioDown (trioUp v) = v := by
  rcases v with ⟨a,c⟩
  change (streamPick (packOcean a c),⟪oceanMode 2,packOcean a c⟫) = _
  rw [pack_pick,packOcean,inner_add_right,real_inner_smul_right,ocean_read,ocean_read,
    stream_embed_tail a 0,stream_all_tail 0,pow_zero,mul_one,zero_add]

def expand := trioUp.prodMap (trioUp.prodMap (ContinuousLinearMap.id ℝ Book))
def compress := trioDown.prodMap (trioDown.prodMap (ContinuousLinearMap.id ℝ Book))

theorem state_inverse (a : State Trio) : compress (expand a) = a := by
  change (trioDown (trioUp a.1),trioDown (trioUp a.2.1),a.2.2) = _
  rw [trio_inverse,trio_inverse]

theorem mixed_maps (M : ℝ) (y : State Trio) :
    drift (mixedLift M) (expand y) = expand (mixedField M y) :=
  mixed_reduction M y.1.1 y.2.1.1 y.1.2 y.2.1.2 y.2.2

variable {M : ℝ} {x : ℝ → State Ocean}
    (hx : ∀ t : ℝ, 0 ≤ t → OrdinaryMotion (mixedPulse oceanRibbon M) 0 0 t x)
include hx

/-- The physical motion starting at rest remains on the exact subsystem.
The transverse coordinate is recovered from the first strip, not fitted. -/
theorem mixed_path :
    (∀ a, NearLip (mixedField M) a) ∧ ∀ t : ℝ, 0 ≤ t →
      Path (mixedField M) univ 0 t (fun s => compress (x s)) ∧ expand (compress (x t)) = x t := by
  refine invariant_path expand compress state_inverse ?_ (mixed_maps M) ?_
  · intro y
    exact drift_lip (mixedLift M) y
      (feedback_valid (mixedBase M) (ribbonFeedback oceanRibbon) y.1)
  · intro t ht
    have hp := (ordinary_path_iff (mixedLift M)).mp (hx t ht)
    rw [map_zero]
    exact ⟨hp.1,fun s hs => ⟨mem_univ _,(hp.2 s hs).2⟩⟩

theorem mixed_enclosure {X V W : Set (State Trio)} {T : ℝ} (hs : 0 ∈ X)
    (h : PanelsWith (packedMixed (mass0 lake) (mass1 lake) (mass2 lake)
      (momentA lake) (momentB lake) tailMass (incident M)) W X T V) :
    x T ∈ expand '' V ∧ (0 < T → ∀ t ∈ Icc 0 T, drift (mixedLift M) (x t) ∈ expand '' W) := by
  rw [← mixed_packed] at h
  obtain ⟨hl,hp⟩ := mixed_path hx
  have hi : compress (x 0) = 0 := (hp 0 le_rfl).1.1
  obtain ⟨ht,hv,hw⟩ := swept_bound (x:=fun t => compress (x t))
    (fun t ht => ((hp t ht).1.2 t (right_mem_Icc.mpr ht)).2)
    (fun _ _ => (hl _).at_continuous) (show compress (x 0) ∈ X by rwa [hi]) h
  refine ⟨⟨_,hv,(hp _ ht).2⟩,fun hT t h' => ⟨_,hw hT t h',?_⟩⟩
  rw [← mixed_maps,(hp _ h'.1).2]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.trio_inverse
#print axioms Kasumi.FreeBoundary.Medium.state_inverse
#print axioms Kasumi.FreeBoundary.Medium.mixed_maps
#print axioms Kasumi.FreeBoundary.Medium.mixed_path
#print axioms Kasumi.FreeBoundary.Medium.mixed_enclosure
