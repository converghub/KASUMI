import ImpactReleaseFieldHeats
import ImpactReleaseFieldWeak

/-! The expanding part of the field occupies positive physical volume.
The same probe detects positive drag and strictly negative reversible
work there, while the two viscous heat densities both vanish. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S)

include d in
theorem fan_subset (h : S.Oriented) (hn : Expanding S) : fanRegion w ⊆ w.box := by
  have hl := sheet_ordered (before_valid d w hn) false false
  have hr := sheet_ordered (ahead_valid d w h) false false
  rw [show (sheet d false false (upstream w)).west = still w.left from w.gas_ends.1] at hl
  intro z hz
  exact ⟨⟨(w.early.trans S.time_pos).le.trans hz.1.1,hz.1.2⟩,
    ⟨(hl _ hz.1).trans hz.2.1.1,hz.2.1.2.trans (hr _ hz.1)⟩,hz.2.2⟩

theorem fan_volume (hn : Expanding S) : 0 < MeasureTheory.volume (fanRegion w) := by
  have hm := fan_marginal S.water.post S.water.v S.depth S.arrive
    (S.water.range S.load) hn w.late.le (fun _ => 1)
  have hi : 0 < ∫ t in S.arrive..w.finish, (t-S.arrive)*1 := by
    apply intervalIntegral.integral_pos w.late
    · fun_prop
    · exact fun t ht => mul_nonneg (sub_nonneg.mpr ht.1.le) zero_le_one
    exact ⟨w.finish,⟨w.late.le,le_rfl⟩,mul_pos (sub_pos.mpr w.late) zero_lt_one⟩
  apply lt_of_le_of_ne bot_le
  intro he
  rw [←(positions hn).1,←(positions hn).2,bulk] at hm
  have hz := Measure.restrict_eq_zero.mpr he.symm
  unfold fanRegion at hz
  rw [hz,integral_zero_measure] at hm
  exact (mul_pos (slope_pos _ (S.water.range _) hn) hi).ne hm

theorem fan_selected (hn : Expanding S) :
    ∀ᵐ z ∂MeasureTheory.volume.restrict (fanRegion w),
      z ∈ fanRegion w ∧ S.arrive < z 0 ∧ ∀ b, fieldPair d w b z = fanPair d b S := by
  have he := Partition.beside_ae S.arrive w.finish (reverseLine S) (reverseLine S) (forward S)
  filter_upwards [Apex.ae_region (fan_ordered w hn),ae_restrict_of_ae he] with z hz hk
  have hl : ¬ z 1 ≤ pos (reverseLine S) (z 0) :=
    fun hu => hk ⟨hz.1.1,⟨hz.1.2.1.1,hu⟩,hz.1.2.2⟩ hz.1
  refine ⟨hz.1,hz.2,fun b => ?_⟩
  rw [fieldPair,if_neg (not_le.mpr hz.2),afterPair,if_pos hz.1.2.1.2,if_neg hl]

theorem streams_distinct (h : S.Oriented) (hn : Expanding S) :
    0 < MeasureTheory.volume (w.box ∩ {z | ∀ b,
      (field d w b false z).v z 2 < (field d w b true z).v z 2}) := by
  refine lt_of_lt_of_le (fan_volume w hn) (measure_mono_ae ?_)
  apply (ae_restrict_iff' (region_compact (fan_ordered w hn)).measurableSet).mp
  filter_upwards [fan_selected d w hn] with z hz
  refine ⟨fan_subset d w h hn hz.1,fun b => ?_⟩
  rw [←field_phase,←field_phase,hz.2.2 b]
  change lateral d b false z < lateral d b true z
  simp only [lateral,sign,if_true,Bool.false_eq_true,if_false]
  linarith only [drift_pos d (z 0)]

theorem fan_work_negative (b i : Bool) (hn : Expanding S) {z : X}
    (hz : z ∈ fanRegion w) (ht : S.arrive < z 0) :
    reversible ((fanPair d b S).phase i) z < 0 := by
  have ht' : Fan.xi S.depth S.arrive z ≤ Fan.tail S.water.post S.water.v (S.water.delta S.load) := by
    have he := hz.2.1.2
    rw [(positions hn).2,right,path_pos] at he
    rw [Fan.xi,div_le_iff₀ (sub_pos.mpr ht)]
    linarith only [he]
  have hp : 0 < S.water.post.p + S.water.delta S.load := by
    change 0 < S.liquid.p + S.water.d + (S.impact - S.water.d)
    rw [S.solid_base]
    linarith only [S.solid.base,S.pressure_pos]
  change reversible (branch d S.water.post S.water.v S.depth S.arrive b i) z < 0
  rw [reversible,dilation d _ _ _ _ b i ht]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hp.trans_le
    (fan_pressure_lower _ _ (S.water.range _) ht'))) (div_pos (Fan.slope_pos _) (sub_pos.mpr ht))

theorem fan_positive (hn : Expanding S) {f : Scalar}
    (hi : IntegrableOn f (fanRegion w) MeasureTheory.volume)
    (hp : ∀ᵐ z ∂MeasureTheory.volume.restrict (fanRegion w), 0 < f z) :
    0 < ∫ z in fanRegion w, f z := by
  haveI : NeZero (MeasureTheory.volume (fanRegion w)) := ⟨(fan_volume w hn).ne'⟩
  have hk : 0 ≤ᵐ[MeasureTheory.volume.restrict (fanRegion w)] f :=
    hp.mono fun _ h => h.le
  apply (integral_nonneg_of_ae hk).lt_of_ne
  intro he
  obtain ⟨_,h,k⟩ := (hp.and ((integral_eq_zero_iff_of_nonneg_ae hk hi).mp he.symm)).exists
  exact h.ne' k

theorem fan_probe (h : S.Oriented) (hn : Expanding S) :
    0 < (∫ z in fanRegion w, testedSource d w (probe w) drag z) ∧
      (∫ z in fanRegion w, bulkWork d w (probe w) z) < 0 := by
  have hs := fan_subset d w h hn
  have hi := ae_restrict_of_ae_restrict_of_subset hs (box_interior w)
  have hd := (measure_drag d w (probe w) h hn (fun b => (probe_smooth w b).continuous)).1
  have hw := (work_decomposition d w (probe w) h hn (probe_smooth w)).1
  refine ⟨fan_positive w hn (hd.mono_set hs) ?_,?_⟩
  · filter_upwards [fan_selected d w hn,hi] with z hz ho
    have hp (b : Bool) : 0 < drag (fieldPair d w b z) z := by
      rw [hz.2.2 b,drag,Fintype.sum_bool]
      have hc := fan_sound w z hn hz.1 hz.2.1
      exact add_pos (drag_positive d _ _ _ _ b true hc) (drag_positive d _ _ _ _ b false hc)
    exact add_pos (mul_pos (probe_pos w false ho) (hp false)) (mul_pos (probe_pos w true ho) (hp true))
  rw [←neg_pos,←integral_neg]
  apply fan_positive w hn (hw.mono_set hs).neg
  filter_upwards [fan_selected d w hn,hi] with z hz ho
  have hp (b i : Bool) : probe w b z * reversible (field d w b i z) z < 0 := by
    rw [←field_phase,hz.2.2 b]
    exact mul_neg_of_pos_of_neg (probe_pos w b ho) (fan_work_negative d w b i hn hz.1 hz.2.1)
  exact neg_pos.mpr (add_neg (add_neg (hp false false) (hp false true))
    (add_neg (hp true false) (hp true true)))

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.fan_subset
#print axioms Kasumi.Impact.Film.Release.fan_volume
#print axioms Kasumi.Impact.Film.Release.fan_selected
#print axioms Kasumi.Impact.Film.Release.streams_distinct
#print axioms Kasumi.Impact.Film.Release.fan_work_negative
#print axioms Kasumi.Impact.Film.Release.fan_positive
#print axioms Kasumi.Impact.Film.Release.fan_probe
