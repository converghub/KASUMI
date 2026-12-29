import ImpactCoarseWaves

/-! At a fixed time every full velocity field is bounded and continuous
away from a null set of planar interfaces. Both assertions are obtained
from the selected solution, not assumed of the reference data. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory Filter
open scoped Topology

variable {t : ℝ} {R : Row}

theorem local_velocity {B : Body} {z : X} (h : SmoothPoint B z) (k : Axis) :
    ContinuousAt (fun y => B.v y k) z := by
  have hm := h.2 .density
  have hv := h.2 (.impulse k)
  rw [show densityAt .density B = B.ρ from funext (space_mass B)] at hm
  rw [show densityAt (.impulse k) B = (fun y => B.ρ y * B.v y k) from
    funext (fun p => space_momentum B p k)] at hv
  apply (hv.div hm h.1.ne').congr
  filter_upwards [hm.eventually_ne h.1.ne'] with p hp
  exact mul_div_cancel_left₀ _ hp

theorem velocity_continuous (h : Good t R) (k : Axis) :
    ∀ᵐ p ∂sectionMeasure t R, ContinuousAt ((snapshot t R.atPoint).v k) p := by
  induction R with
  | cell l r B =>
    filter_upwards [ae_restrict_mem (show MeasurableSet (footprint (pos l t) (pos r t))
      from measurableSet_Icc)] with p hp
    exact (local_velocity (h.2 p hp) k).comp (embed_cont t).continuousAt
  | join L R c q ihl ihr =>
    rw [join_measure h,ae_add_measure_iff]
    rw [Good] at h
    constructor
    · have hn : ∀ᵐ p : Vec ∂volume, p 0 ≠ pos L.east t :=
        Measure.ae_eval_ne (fun _ : Axis => (volume : Measure ℝ)) 0 _
      filter_upwards [ihl h.1,slab_ae (pos L.west t) (pos L.east t),ae_restrict_of_ae hn]
        with p hc hp hne
      have hs : ∀ᶠ y : Vec in 𝓝 p, y 0 < pos L.east t :=
        (continuous_apply 0).continuousAt.eventually_lt continuousAt_const (hp.2.1.lt_of_ne hne)
      apply hc.congr
      filter_upwards [hs] with y hy
      have he : (L.join R c q).atPoint (embed t y) = L.atPoint (embed t y) := if_pos hy.le
      simp only [snapshot,he]
    filter_upwards [ihr h.2.1,slab_ae (pos R.west t) (pos R.east t)] with p hc hp
    have hx := hp.1
    rw [←h.2.2] at hx
    have hs : ∀ᶠ y : Vec in 𝓝 p, pos L.east t < y 0 :=
      continuousAt_const.eventually_lt (continuous_apply 0).continuousAt hx
    apply hc.congr
    filter_upwards [hs] with y hy
    have he : (L.join R c q).atPoint (embed t y) = R.atPoint (embed t y) :=
      if_neg (not_le.mpr hy)
    simp only [snapshot,he]

theorem velocity_bound (h : Good t R) (k : Axis) :
    ∃ A : ℝ, ∀ p ∈ footprint (pos R.west t) (pos R.east t),
      |(snapshot t R.atPoint).v k p| ≤ A := by
  induction R with
  | cell l r B =>
    have hc : ContinuousOn (fun p => B.v (embed t p) k)
        (footprint (pos l t) (pos r t)) := fun p hp =>
      ((local_velocity (h.2 p hp) k).comp (embed_cont t).continuousAt).continuousWithinAt
    obtain ⟨A,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨A,fun p hp => (Real.norm_eq_abs _).symm.le.trans (ha p hp)⟩
  | join L R c q ihl ihr =>
    rw [Good] at h
    obtain ⟨A,ha⟩ := ihl h.1
    obtain ⟨B,hb⟩ := ihr h.2.1
    refine ⟨max A B,fun p hp => ?_⟩
    obtain ⟨hx,hy⟩ := (footprint_iff p).mp hp
    by_cases he : p 0 ≤ pos L.east t
    · have eqn : (L.join R c q).atPoint (embed t p) = L.atPoint (embed t p) := if_pos he
      simp only [snapshot,eqn]
      exact (ha p ((footprint_iff _).mpr ⟨⟨hx.1,he⟩,hy⟩)).trans (le_max_left _ _)
    have eqn : (L.join R c q).atPoint (embed t p) = R.atPoint (embed t p) := if_neg he
    simp only [snapshot,eqn]
    rw [h.2.2] at he
    exact (hb p ((footprint_iff _).mpr ⟨⟨(lt_of_not_ge he).le,hx.2⟩,hy⟩)).trans (le_max_right _ _)

theorem actual_velocity (d : Setup) {S : Stack} (w : Window S) (b i : Bool)
    (h : S.Oriented) (ht : t ∈ Set.Icc w.start w.finish) (k : Axis) :
    (∀ᵐ p ∂domain w, ContinuousAt ((stateAt d w b i t).v k) p) ∧
    ∃ A : ℝ, ∀ p ∈ footprint w.left w.right, |(stateAt d w b i t).v k p| ≤ A := by
  have hg := actual_good d w b i h ht
  rw [row_actual]
  refine ⟨?_,?_⟩
  · rw [←row_domain d w b i t]
    exact velocity_continuous hg k
  have hw : (row d w b i t).west = still w.left := by
    unfold row terminalRow
    split_ifs
    · rfl
    all_goals exact w.gas_ends.1
  have he : (row d w b i t).east = still w.right := by
    unfold row terminalRow
    split_ifs <;> rfl
  have hm := velocity_bound hg k
  rwa [hw,he,still_pos,still_pos] at hm

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.local_velocity
#print axioms Kasumi.Impact.Coarse.velocity_continuous
#print axioms Kasumi.Impact.Coarse.velocity_bound
#print axioms Kasumi.Impact.Coarse.actual_velocity
