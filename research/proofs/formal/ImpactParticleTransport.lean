import ImpactParticleBoost
import Mathlib.MeasureTheory.Function.Jacobian

/-! Change of variables on arbitrary measurable sets of labels. Partition
at the *material* shock. The closed incoming side uses the incoming
derivative there, so no exceptional mass on the front is assumed away. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled Set MeasureTheory Filter
open scoped ENNReal

theorem det_entries (L : Vec →L[ℝ] Vec) : L.det = jac (entries L) := by
  have he : LinearMap.toMatrix' L.toLinearMap = Matrix.of (entries L) := by
    ext i j
    have hs : (Pi.single j 1 : Vec) = fun k => if k = j then 1 else 0 := by
      funext k
      exact Pi.single_apply _ _ _
    rw [LinearMap.toMatrix'_apply,Matrix.of_apply,entries,hs]
    rfl
  rw [jac,← he,LinearMap.det_toMatrix']

variable (c : Vec) (p : ParticleData) (t : ℝ) (ρ ρ₀ : Vec → ℝ)
  (g : Vec → ℝ≥0∞) {S : Set Vec}

theorem branch_scale_pos (j : Bool) : 0 < branchScale p j := by
  cases j
  · exact one_pos
  exact inv_pos.mpr (zero_lt_one.trans p.compression)

theorem track_on_side {j : Bool} {Y : Vec} (h : crossingSide p t Y = j) :
    track p t Y = trackBranch p j t Y := by
  rw [← h,crossingSide]
  split
  · exact track_left p _ _ ‹_›
  exact track_right p _ _ (not_le.mp ‹_›).le

theorem track_branch_integral (ha : Differentiable ℝ p.A) (hh : Differentiable ℝ (p.H t))
    (hs : MeasurableSet S) (j : Bool) (hj : ∀ Y ∈ S, crossingSide p t Y = j)
    (hm : ∀ Y ∈ S, ρ (boostPath c (track p) t Y) * branchScale p (crossingSide p t Y) = ρ₀ Y) :
    ∫⁻ x in boostPath c (track p) t '' S, ENNReal.ofReal (ρ x) * g x =
      ∫⁻ Y in S, ENNReal.ofReal (ρ₀ Y) * g (boostPath c (track p) t Y) := by
  let F := boostPath c (track p) t
  let L := fun Y : Vec => trackLinear (branchScale p j) t (deriv p.A (Y 1)) (deriv (p.H t) (Y 1))
  have hL : ∀ Y ∈ S, HasFDerivWithinAt F (L Y) S Y := by
    intro Y hY
    have he : EqOn (track p t) (trackBranch p j t) S :=
      fun Z hZ => track_on_side p t (hj Z hZ)
    have hr := branch_fderivative p j t Y (ha _).hasDerivAt (hh _).hasDerivAt
    exact (hr.hasFDerivWithinAt.congr he (he hY)).add_const (t • c)
  have hi : Function.Injective F := (boostHomeo c p t).injective
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hL hi.injOn]
  apply setLIntegral_congr_fun hs
  refine Eventually.of_forall fun Y hY => ?_
  have hd : (L Y).det = branchScale p j := by rw [det_entries,track_entries,track_jac]
  have hp := branch_scale_pos p j
  rw [hd,abs_of_pos hp,←hm Y hY,hj Y hY,ENNReal.ofReal_mul' hp.le,mul_left_comm,mul_assoc]

theorem track_transport (ha : Differentiable ℝ p.A) (hh : Differentiable ℝ (p.H t))
    (hs : MeasurableSet S)
    (hm : ∀ Y ∈ S, ρ (boostPath c (track p) t Y) * branchScale p (crossingSide p t Y) = ρ₀ Y) :
    ∫⁻ x in boostPath c (track p) t '' S, ENNReal.ofReal (ρ x) * g x =
      ∫⁻ Y in S, ENNReal.ofReal (ρ₀ Y) * g (boostPath c (track p) t Y) := by
  let A := {Y : Vec | crossingLabel p t Y ≤ 0}
  let F := boostPath c (track p) t
  have hc : Continuous (crossingLabel p t) :=
    (crossing_continuous p).comp (continuous_const.prodMk continuous_id)
  have hA : MeasurableSet A := (isClosed_le hc continuous_const).measurableSet
  have hD : Disjoint (S ∩ A) (S \ A) := disjoint_left.mpr fun _ h k => k.2 h.2
  have hF : MeasurableEmbedding F := (boostHomeo c p t).measurableEmbedding
  have hl := track_branch_integral c p t ρ ρ₀ g ha hh (hs.inter hA) false
    (fun _ h => if_pos h.2) (fun _ h => hm _ h.1)
  have hr := track_branch_integral c p t ρ ρ₀ g ha hh (hs.diff hA) true
    (fun _ h => if_neg h.2) (fun _ h => hm _ h.1)
  rw [← inter_union_diff S A,image_union,
    lintegral_union (hF.measurableSet_image' (hs.diff hA))
      (disjoint_image_of_injective hF.injective hD),
    lintegral_union (hs.diff hA) hD,hl,hr]

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.det_entries
#print axioms Kasumi.Impact.Atlas.Rail.branch_scale_pos
#print axioms Kasumi.Impact.Atlas.Rail.track_on_side
#print axioms Kasumi.Impact.Atlas.Rail.track_branch_integral
#print axioms Kasumi.Impact.Atlas.Rail.track_transport
