import ImpactCylinderRimEnvelope

/-! A physical direction attaining the joint obstruction. At small width
budgets it changes drag while compensating both shears. At large budgets
it exchanges shock and slip. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


open scoped Topology
variable {r c} {p T a b : ℝ}

theorem drag_floor_pos (hp : 0 < p) : 0 < dragFloor p :=
  div_pos (by norm_num) (mul_pos hp contrast_range.1)

theorem global_direction (c : Arc) (a b : ℝ) (hp : 0 < p) :
    ∃ z : Channels, ∃ j, z j = globalFloor p ∧
      ∀ d : CappedView c p a b, |lensForm c d.val.chamber z| ≤ 1 := by
  rcases le_total (dragFloor p) (1+2/p) with h|h
  · exact ⟨exchangeMode p,0,(max_eq_left h).symm,fun d => exchange_bound hp d.val⟩
  refine ⟨dragFloor p • dragMode p,1,?_,fun d => ?_⟩
  · simp [dragMode,globalFloor,max_eq_right h]
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (drag_floor_pos hp)]
  refine (mul_le_mul_of_nonneg_left (drag_bound c d.property) (drag_floor_pos hp).le).trans_eq ?_
  have hc := contrast_range.1
  unfold dragFloor
  field_simp

theorem capped_shift (hr : InteriorRun r c T) (hb : Band c a b)
    {q : Rig} {g : Profile} (hq : InteriorRun q c T) {t : ℝ} {z : Channels}
    (he : physicalChannels (report q g c v T a b) =
      physicalChannels (report r f c v T a b) + t • z) (d : CappedView c p a b)
    (hd : |lensForm c d.val.chamber z| ≤ 1) :
    |cappedScan r f c p T a b d - cappedScan q g c p T a b d| ≤ |t| := by
  have h : (d.val.high-d.val.low)/(b-a) ∈ Icc (0:ℝ) 1 := by
    have hh := sub_pos.mpr hb.ordered
    exact ⟨div_nonneg (sub_nonneg.mpr d.val.interval.ordered.le) hh.le,(div_le_one hh).mpr d.val.size⟩
  rw [cappedScan,cappedScan,scan_law f v hr hb d.val,scan_law g v hq hb d.val,he,
    map_add,map_smul,smul_eq_mul,mul_add,sub_add_cancel_left,abs_neg,abs_mul,abs_mul,abs_of_nonneg h.1]
  exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h.2).trans
    (mul_le_of_le_one_right (abs_nonneg _) hd)

theorem line_window (z : Channels) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ →
      possible r f c v T a b (physicalChannels (report r f c v T a b) + t • z) := by
  let x := physicalChannels (report r f c v T a b)
  have ht : Tendsto (fun t : ℝ => x + t • z) (𝓝 0) (𝓝 x) := by
    have hc : Continuous fun t : ℝ => x + t • z := by fun_prop
    simpa using hc.tendsto 0
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (physical_interior f v hr hb))
  exact ⟨δ/2,half_pos hδ,fun _ ht => hd (by rw [Real.dist_eq,sub_zero]; exact ht.trans_lt (half_lt_self hδ))⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.drag_floor_pos
#print axioms Kasumi.Impact.Atlas.Cylinder.global_direction
#print axioms Kasumi.Impact.Atlas.Cylinder.capped_shift
#print axioms Kasumi.Impact.Atlas.Cylinder.line_window
