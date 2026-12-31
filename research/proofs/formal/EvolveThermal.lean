import EvolveThermalFlow

/-! The separation persists on open space-time regions. The optimal radius
for a single estimate of the three energy fields on this pair is one half,
both pointwise in the uniform norm and up to null sets. -/
noncomputable section
namespace Kasumi.General.Thermal
open Coupled MeasureTheory Filter
open scoped Topology

theorem center_nhds {t : ℝ} (ht : 0 < t) (hu : t < 1) : box ∈ 𝓝 (center t) := by
  have hm : center t 0 ∈ Set.Ioo (0 : ℝ) 1 := by simp [center, ht, hu]
  have T : ∀ᶠ x in 𝓝 (center t), x 0 ∈ Set.Ioo (0 : ℝ) 1 :=
    (continuous_apply 0).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hm)
  have S : ∀ᶠ x in 𝓝 (center t), ∀ j : Axis, |x j.succ| < 1 := by
    refine eventually_all.mpr fun j => ?_
    exact (continuous_apply j.succ).abs.continuousAt.eventually
      (eventually_lt_nhds (by simp [center, Pi.single_apply]))
  filter_upwards [T, S] with x hx hs
  exact ⟨hx.1.le, hx.2.le, fun j => (hs j).le⟩

theorem positive_gap {r : ℝ} (hr : r < 1) :
    0 < volume {x ∈ box | r < (field true 0).e x - (field false 0).e x} := by
  let t := (1 + max r 0) / 2
  have ha : max r 0 < 1 := max_lt hr zero_lt_one
  have ht : 0 < t := by unfold t; linarith [le_max_right r 0]
  have hu : t < 1 := by unfold t; linarith
  have hg : r < (field true 0).e (center t) - (field false 0).e (center t) := by
    rw [center_gap]
    unfold t
    nlinarith [le_max_left r 0, sq_pos_of_pos (sub_pos.mpr ha)]
  apply Measure.measure_pos_of_mem_nhds volume (x := center t)
  have hc := (energy_c1 true 0).continuous.sub (energy_c1 false 0).continuous
  exact inter_mem (center_nhds ht hu) ((isOpen_lt continuous_const hc).mem_nhds hg)

theorem lower (y : ℝ) : ∃ b, 1/2 ≤ |y - (field b 0).e (center 1)| := by
  have h : (field true 0).e (center 1) - (field false 0).e (center 1) = 1 := separation
  by_cases hy : 1/2 ≤ y - (field false 0).e (center 1)
  · exact ⟨false, hy.trans (le_abs_self _)⟩
  · exact ⟨true, le_trans (by linarith) (neg_le_abs _)⟩

theorem essential_lower (estimate : Scalar) {R : ℝ}
    (good : ∀ b, ∀ᵐ x ∂volume.restrict box, |estimate x - (field b 0).e x| ≤ R) :
    1/2 ≤ R := by
  by_contra! h
  have sep := positive_gap (r := 2 * R) (by linarith)
  have hz : ∀ᵐ x ∂volume, ¬ (x ∈ box ∧ 2 * R < (field true 0).e x - (field false 0).e x) := by
    filter_upwards [(ae_restrict_iff' box_closed.measurableSet).mp (good false),
      (ae_restrict_iff' box_closed.measurableSet).mp (good true)] with x hf ht
    rintro ⟨hx,hgap⟩
    linarith only [hgap, (abs_le.mp (hf hx)).2, (abs_le.mp (ht hx)).1]
  exact sep.ne' (by simpa only [not_not] using ae_iff.mp hz)

def midpoint (i : Axis) (x : X) := base i + direction i * (shift true x / 2)

theorem midpoint_eq (i : Axis) (x : X) :
    midpoint i x = ((field false i).e x + (field true i).e x) / 2 := by
  simp [midpoint, field, liftField, shift, amplitude]
  ring

theorem midpoint_upper (b : Bool) (i : Axis) {x : X} (h : x ∈ box) :
    |midpoint i x - (field b i).e x| ≤ 1/2 := by
  have hb : shift false x = 0 := by simp [shift, amplitude]
  obtain ⟨hl,hu⟩ := shift_bounds true h
  cases b <;> fin_cases i <;>
    norm_num [midpoint, field, liftField, hb, direction, abs_le] <;>
    constructor <;> linarith

theorem uniform_radius {R : ℝ} :
    (∃ v : Axis → Scalar, ∀ b i x, x ∈ box → |v i x - (field b i).e x| ≤ R) ↔
      1/2 ≤ R := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨b,hb⟩ := lower (v 0 (center 1))
    exact hb.trans (hv b 0 _ (center_mem zero_le_one le_rfl))
  · exact fun h => ⟨midpoint, fun b i _ hx => (midpoint_upper b i hx).trans h⟩

theorem essential_radius {R : ℝ} :
    (∃ v : Axis → Scalar, ∀ b i, ∀ᵐ x ∂volume.restrict box,
      |v i x - (field b i).e x| ≤ R) ↔ 1/2 ≤ R := by
  constructor
  · rintro ⟨v,hv⟩
    exact essential_lower (v 0) (fun b => hv b 0)
  · intro h
    refine ⟨midpoint, fun b i => ?_⟩
    filter_upwards [ae_restrict_mem box_closed.measurableSet] with x hx
    exact (midpoint_upper b i hx).trans h

end Kasumi.General.Thermal
#print axioms Kasumi.General.Thermal.center_nhds
#print axioms Kasumi.General.Thermal.positive_gap
#print axioms Kasumi.General.Thermal.lower
#print axioms Kasumi.General.Thermal.essential_lower
#print axioms Kasumi.General.Thermal.midpoint_eq
#print axioms Kasumi.General.Thermal.midpoint_upper
#print axioms Kasumi.General.Thermal.uniform_radius
#print axioms Kasumi.General.Thermal.essential_radius
