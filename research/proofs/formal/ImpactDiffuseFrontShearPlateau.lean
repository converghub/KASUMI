import ImpactDiffuseFrontShearSignal

/-!
Compact mixed-state sets for whole Mach ranges. Closing the physical range of the transverse
temperature parameter includes both limits at infinity, still strictly below the protected
thermodynamic threshold.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Rail.Stability (encode)

def ratio (M : ℝ) := (3*M-1)/2

def thermalScale (w : Medium) (M : ℝ) :=
  8*(2*w.c^2*(ratio M-1)^3/ratio M)/w.B

def stateMap (w : Medium) (v : ℝ × ℝ) :=
  Envelope.pair (ratio v.1)⁻¹ (Real.log (thermalScale w v.1*v.2))

def closedStrip (w : Medium) (K : Set ℝ) :=
  stateMap w '' (K ×ˢ Icc (1/32 : ℝ) (1/16))

variable (w : Medium) (K : Set ℝ)

theorem ratio_injective : Function.Injective (fun M => (ratio M)⁻¹) := by
  intro x y h
  rw [inv_inj,ratio,ratio] at h
  linarith only [h]

theorem ratio_pos (M : ℝ) (hm : 1 < M) : 0 < ratio M :=
  by unfold ratio; linarith only [hm]

theorem thermalScale_pos (M : ℝ) (hm : 1 < M) : 0 < thermalScale w M :=
  (setup w M 0 hm).scale_pos

theorem continuous_stateMap (h : K ⊆ Ioi 1) :
    ContinuousOn (stateMap w) (K ×ˢ Icc (1/32 : ℝ) (1/16)) := by
  let S := K ×ˢ Icc (1/32 : ℝ) (1/16)
  have hc : ContinuousOn (fun v : ℝ × ℝ => ratio v.1) S :=
    (((continuous_const.mul continuous_fst).sub continuous_const).div_const _).continuousOn
  have hn : ∀ v ∈ S, ratio v.1 ≠ 0 := fun v hv => (ratio_pos _ (h hv.1)).ne'
  have ha : ContinuousOn (fun v : ℝ × ℝ => thermalScale w v.1) S :=
    (continuousOn_const.mul ((continuousOn_const.mul ((hc.sub continuousOn_const).pow 3)).div
      hc hn)).div_const _
  have hb : ContinuousOn (fun v : ℝ × ℝ => Real.log (thermalScale w v.1*v.2)) S := by
    apply (ha.mul continuous_snd.continuousOn).log
    intro v hv
    exact (mul_pos (thermalScale_pos w _ (h hv.1)) (lt_of_lt_of_le (by norm_num) hv.2.1)).ne'
  rw [show stateMap w = (encode 1) ∘ fun v : ℝ × ℝ =>
    ((ratio v.1)⁻¹,Real.log (thermalScale w v.1*v.2)) by
    funext v; simp [stateMap,encode]]
  exact (Rail.Stability.smooth_encode 1).continuous.comp_continuousOn
    ((hc.inv₀ hn).prodMk hb)

theorem strip_compact (hk : IsCompact K) (h : K ⊆ Ioi 1) : IsCompact (closedStrip w K) :=
  (hk.prod isCompact_Icc).image_of_continuousOn (continuous_stateMap w K h)

theorem strip_covers (D : Regime) (hw : D.toMedium = w) (hm : D.mach ∈ K) (y : ℝ) :
    hiddenState D y ∈ closedStrip w K := by
  refine ⟨(D.mach,DiffuseFront.upstream y),⟨hm,(bounds y).1.le,(bounds y).2.le⟩,?_⟩
  rw [← hw]
  simp only [stateMap,hiddenState,ent,temp,Bool.false_eq_true,if_false,add_zero]
  rfl

theorem strip_unseen (D : Regime) (hw : D.toMedium = w) (h : K ⊆ Ioi 1) :
    closedStrip w K ⊆ Observation.hidden positive (occupied D) := by
  rintro _ ⟨⟨M,u⟩,⟨hM,hu⟩,rfl⟩
  rw [←hw]
  let E := setup D.toMedium M 0 (h hM)
  rw [Observation.hidden,(occupied_closed D).closure_eq]
  refine ⟨inv_pos.mpr E.r_pos,?_⟩
  change ¬ 2*E.k*(1-E.r⁻¹)^3 ≤ E.B*Real.exp (Real.log (E.scale*u))*(E.r⁻¹)^2
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  rw [mixed_threshold,Real.exp_log (mul_pos E.scale_pos hp)]
  exact not_le.mpr (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (lt_of_le_of_lt hu.2 (by norm_num))
      E.scale_pos) E.B_pos) (sq_pos_of_pos (inv_pos.mpr E.r_pos)))

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.ratio_injective
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.ratio_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.thermalScale_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.continuous_stateMap
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.strip_compact
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.strip_covers
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.strip_unseen
