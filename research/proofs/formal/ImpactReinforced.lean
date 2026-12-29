import ImpactReinforcedJointFit

/-! Elastic substitution for the coupled atlas. See `all_mach` for
the original chart family, `chart_criterion` for arbitrary C² charts,
`simultaneous` for the transverse spectrum over the whole Mach family
and `optimal_upper` and `optimal_lower` for noisy probe calibration.

The results below concern the three directional curvatures on one rig.
For a common additive chart correction across a full compression sweep
the two normal responses are pinned. The transverse response may still
be arbitrarily large. `JointFit` records the physical realizations. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig)

variable {α : Type} {r : Rig} {Q : Bool → ℝ} {V T : Set ℝ} {ε w : ℝ}

theorem joint_design (plan : Laboratory r → Survey α) (hε : 0 < ε)
    (hw : max (weight r) (chartWeight r (commonFloor r Q)) ≤ w) :
    (∃ S f m, JointFit r plan V T Q ε w S f m) ↔
      (∀ j, relaxationGap r j < Q j) ∧ Identified r V Q ∧ (Accumulates T 0 → w = weight r) := by
  constructor
  · rintro ⟨_,_,_,h⟩
    exact required h
  rintro ⟨hq,hv,ht⟩
  obtain ⟨S,f,h⟩ := designed plan hε hq hv ht hw
  exact ⟨S,f,_,h⟩

theorem joint_unbounded (plan : Laboratory r → Survey α) (hε : 0 < ε) :
    (∀ L : ℝ, ∃ w S f m, JointFit r plan V T Q ε w S f m ∧ L < 2*w*r.d.k) ↔
      (∀ j, relaxationGap r j < Q j) ∧ Identified r V Q ∧ ¬ Accumulates T 0 := by
  constructor
  · intro h
    obtain ⟨w,_,_,_,ha,hL⟩ := h (minimumResponse r)
    obtain ⟨hq,hv,ht⟩ := required ha
    exact ⟨hq,hv,fun he => hL.ne (congrArg (fun y => 2*y*r.d.k) (ht he).symm)⟩
  rintro ⟨hq,hv,ht⟩ L
  obtain ⟨w,S,f,h,hL⟩ := joint_above plan hε hq hv ht L
  exact ⟨w,S,f,_,h,hL⟩

theorem joint_spectrum (plan : Laboratory r → Survey α)
    (hV : V.Finite) (hT : T.Finite) (hε : 0 < ε) (L : ℝ) :
    (∃ w S f m, JointFit r plan V T Q ε w S f m ∧ L < 2*w*r.d.k) ↔
      ∀ j, relaxationGap r j < Q j := by
  constructor
  · rintro ⟨_,_,_,_,h,_⟩
    exact (required h).1
  intro hq
  exact (joint_unbounded plan hε).mpr ⟨hq,fun _ h => False.elim (not_accumulating hV _ h),
    not_accumulating hT 0⟩ L

theorem zero_volumes (r : Rig) (V : Set ℝ) (hε : 0 < ε) :
    PreservedVolumes r V ε (fun _ => 0) := by
  refine ⟨⟨contDiff_const,fun x => ?_⟩,fun τ _ => ⟨rfl,hasDerivAt_const τ _⟩,
    fun _ _ _ => EventuallyEq.rfl⟩
  simpa only [deriv_const,abs_zero,add_zero] using hε

theorem common_sweep (plan : Laboratory r → Survey α) (hε : 0 < ε) (M : ℝ) :
    (∀ L : ℝ, ∃ w S f m, JointFit r plan V T Q ε w S f m ∧ L < 2*w*r.d.k ∧
        ∀ q, SameSweep r M q → FrontReadings q S f) ↔
      Q = uncorrected r ∧ ¬ Accumulates T 0 := by
  constructor
  · intro h
    obtain ⟨w,S,f,m,ha,hL,hp⟩ := h (minimumResponse r)
    have hc : ContDiff ℝ 2 f := ha.volumes.small.smooth.of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
    exact ⟨common_front_rigidity ha.twin ha.normal M hc hp,
      fun he => hL.ne (congrArg (fun y => 2*y*r.d.k) ((required ha).2.2 he).symm)⟩
  rintro ⟨rfl,ht⟩ L
  let w := max (weight r) (L / (2*r.d.k)) + 1
  have hn : max (weight r) (L / (2*r.d.k)) < w := lt_add_one _
  have hw : weight r ≤ w := (le_max_left _ _).trans hn.le
  have hL := (div_lt_iff₀' (mul_pos zero_lt_two r.d.stiffness)).mp
    ((le_max_right _ _).trans_lt hn)
  obtain ⟨S,h,hc,hs,hl,ha⟩ := calibration_preserves plan ht hw hε
  exact ⟨w,S,fun _ => 0,mixedMargin r,
    ⟨h,hc,zero_volumes r V hε,hs,hl,ha,base_response h,realized h,
      fun p c v _ hx hy i => moving_response h p c v hx hy i⟩,
    by linarith only [hL],fun q hq => every_front h q hq.1⟩

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.joint_design
#print axioms Kasumi.Impact.Atlas.Reinforced.joint_unbounded
#print axioms Kasumi.Impact.Atlas.Reinforced.joint_spectrum
#print axioms Kasumi.Impact.Atlas.Reinforced.zero_volumes
#print axioms Kasumi.Impact.Atlas.Reinforced.common_sweep
