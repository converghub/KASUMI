import ImpactWedge

/-! Gauss balance at a wedge apex. Only the reference current must extend
smoothly to the entire closed box. At a collapsed initial section, different
normal fractions may have different limits at the same physical point. -/

noncomputable section
namespace Kasumi.Impact.Apex
open Coupled Wedge MeasureTheory Finset Filter Topology

def weighted (a b : ℝ) (l r : Line) (f : Scalar) :=
  ∫ z in reference a b, width l r (z 0) * f (chart l r z)

structure Regular (a b : ℝ) (l r : Line) (C F : Current) : Prop where
  extend : ∀ i z, z ∈ reference a b → ContDiffAt ℝ 1 (F i) z
  agree : ∀ i (z : X), a < z 0 → F i z = C i (chart l r z)
  physical : ∀ i z, z ∈ reference a b → a < z 0 →
    DifferentiableAt ℝ (C i) (chart l r z)
  start : width l r a = 0 ∨ ∀ i (z : X), z 0 = a → F i z = C i (chart l r z)

/-- The Piola current computed from the smooth reference values. -/
def lift (l r : Line) (F : Current) : Current := fun i z =>
  if i = 1 then F 1 z - speed l r (z 1) * F 0 z else width l r (z 0) * F i z

variable {a b : ℝ} {l r : Line} {C F : Current} {φ : Scalar}

theorem chart_smooth (l r : Line) : ContDiff ℝ 1 (chart l r) := by
  rw [←funext (warp_eq l r)]
  exact contDiff_id.add (((offset_smooth l r).of_le (by norm_num)).smul contDiff_const)

namespace Regular

theorem test (h : Regular a b l r C F) (hp : ContDiff ℝ 1 φ) :
    Regular a b l r (Wedge.test φ C) (Wedge.test (φ ∘ chart l r) F) := by
  refine ⟨fun i z hz => (hp.comp (chart_smooth l r)).contDiffAt.mul (h.extend i z hz),
    ?_, fun i z hz ht => (hp.differentiable le_rfl _).mul (h.physical i z hz ht), ?_⟩
  · intro i z ht
    exact congrArg ((φ (chart l r z)) * ·) (h.agree i z ht)
  · exact h.start.imp_right fun hs i z ht => congrArg ((φ (chart l r z)) * ·) (hs i z ht)

theorem lift_smooth (h : Regular a b l r C F) (i : Slot) {z : X}
    (hz : z ∈ reference a b) : ContDiffAt ℝ 1 (lift l r F i) z := by
  by_cases hi : i = 1
  · have hs : ContDiff ℝ 1 (fun w : X => speed l r (w 1)) :=
      contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ (1 : Slot)))
    subst i
    exact (h.extend 1 z hz).sub (hs.contDiffAt.mul (h.extend 0 z hz))
  have hp (L : Line) : ContDiff ℝ 1 (fun w : X => pos L (w 0)) :=
    contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Slot)))
  unfold lift
  simp only [if_neg hi]
  exact ((hp r).sub (hp l)).contDiffAt.mul (h.extend i z hz)

theorem lift_integrable (h : Regular a b l r C F) :
    IntegrableOn (divergence (lift l r F)) (reference a b) volume := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  apply continuousOn_finset_sum
  intro i _
  have hd : ContinuousOn (fderiv ℝ (lift l r F i)) (reference a b) := fun _ hz =>
    ((h.lift_smooth i hz).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  exact hd.clm_apply continuousOn_const

theorem lift_eq (h : Regular a b l r C F) (i : Slot) {z : X} (ht : a < z 0) :
    lift l r F i z = Chart.pull 1 (offset l r) C i z := by
  by_cases hi : i = 1
  · subst i
    rw [pull_normal]
    simp only [lift,if_true,through,h.agree _ _ ht]
  rw [pull_other _ _ _ _ hi]
  simp only [lift,hi,if_false,h.agree _ _ ht]

theorem rate (h : Regular a b l r C F) {z : X} (hz : z ∈ reference a b)
    (ht : a < z 0) :
    divergence (lift l r F) z = width l r (z 0) * divergence C (chart l r z) := by
  have e (i : Slot) : lift l r F i =ᶠ[𝓝 z] Chart.pull 1 (offset l r) C i := by
    have he : ∀ᶠ w : X in 𝓝 z, a < w 0 :=
      continuousAt_const.eventually_lt (continuous_apply 0).continuousAt ht
    exact he.mono fun _ hw => h.lift_eq i hw
  have hc (i : Slot) : DifferentiableAt ℝ (C i) (Chart.warp 1 (offset l r) z) := by
    rw [warp_eq]
    exact h.physical i z hz ht
  calc
    _ = divergence (Chart.pull 1 (offset l r) C) z := by
      apply sum_congr rfl
      intro i _
      unfold dx
      rw [(e i).fderiv_eq]
    _ = _ := by rw [Chart.piola (offset_smooth l r).contDiffAt hc,weight_eq,warp_eq]

end Regular

theorem ae_reference (a b : ℝ) :
    ∀ᵐ z ∂volume.restrict (reference a b), z ∈ reference a b ∧ a < z 0 := by
  have hn : ∀ᵐ z : X ∂volume, z 0 ≠ a :=
    Measure.ae_eval_ne (fun _ : Slot => (volume : Measure ℝ)) 0 a
  filter_upwards [ae_restrict_mem (show MeasurableSet (reference a b) from measurableSet_Icc),
    ae_restrict_of_ae hn] with z hz he
  exact ⟨hz,lt_of_le_of_ne ((reference_iff _).mp hz).1.1 he.symm⟩

theorem ae_footprint (a b : ℝ) :
    ∀ᵐ y ∂volume.restrict (footprint a b), a < y 0 := by
  have hn : ∀ᵐ y : Vec ∂volume, y 0 ≠ a :=
    Measure.ae_eval_ne (fun _ : Axis => (volume : Measure ℝ)) 0 a
  filter_upwards [ae_restrict_mem (show MeasurableSet (footprint a b) from measurableSet_Icc),
    ae_restrict_of_ae hn] with y hy he
  exact lt_of_le_of_ne ((footprint_iff _).mp hy).1.1 he.symm

namespace Regular

theorem rate_ae (h : Regular a b l r C F) :
    divergence (lift l r F) =ᵐ[volume.restrict (reference a b)]
      fun z => width l r (z 0) * divergence C (chart l r z) :=
  (ae_reference a b).mono fun _ hz => h.rate hz.1 hz.2

theorem integrable (h : Regular a b l r C F) :
    IntegrableOn (fun z => width l r (z 0) * divergence C (chart l r z))
      (reference a b) volume :=
  Integrable.congr h.lift_integrable h.rate_ae

theorem flux_eq (h : Regular a b l r C F) (hab : a ≤ b) (ho : Ordered a b l r)
    (t : X) (ht : t 0 ∈ Set.Icc a b) (k : Slot) :
    Chart.flux (box hab) (lift l r F) k t =
      Chart.flux (box hab) (Chart.pull 1 (offset l r) C) k t := by
  unfold Chart.flux Chart.edge
  apply integral_congr_ae
  by_cases hk : k = 0
  · subst k
    apply Eventually.of_forall
    intro y
    let z : X := (0 : Slot).insertNth (t 0) y
    have hz : z 0 = t 0 := Fin.insertNth_apply_same _ _ _
    change lift l r F 0 z = Chart.pull 1 (offset l r) C 0 z
    rcases ht.1.eq_or_lt with he|he
    · rw [pull_other _ _ _ _ (by decide : (0 : Slot) ≠ 1)]
      change width l r (z 0) * F 0 z = _
      rcases (ho _ ht).eq_or_lt with hw|hw
      · rw [hz,width,hw,sub_self,zero_mul,zero_mul]
      have hp : 0 < width l r a := by rw [he]; exact sub_pos.mpr hw
      rw [h.start.resolve_left hp.ne' 0 z (hz.trans he.symm)]
    · exact h.lift_eq 0 (he.trans_eq hz.symm)
  rw [plane_space _ hk]
  filter_upwards [ae_footprint a b] with y hy
  apply h.lift_eq
  fin_cases k
  · contradiction
  all_goals exact hy

end Regular

theorem gauss (hab : a < b) (ho : Ordered a b l r) (h : Regular a b l r C F) :
    weighted a b l r (divergence C) =
    slice b (pos l b) (pos r b) C - slice a (pos l a) (pos r a) C +
      (face a b r C - face a b l C) + walls a b l r C := by
  have upper := h.flux_eq hab.le ho (box hab.le).b ⟨hab.le,le_rfl⟩
  have lower := h.flux_eq hab.le ho (box hab.le).a ⟨le_rfl,hab.le⟩
  have wall : Chart.wall (box hab.le) (lift l r F) =
      Chart.wall (box hab.le) (Chart.pull 1 (offset l r) C) := by
    unfold Chart.wall
    simp_rw [upper,lower]
  unfold weighted
  rw [←integral_congr_ae h.rate_ae]
  change (∫ z, divergence (lift l r F) z ∂Chart.cube (box hab.le)) = _
  rw [Chart.gauss (box hab.le) _ (fun _ hz i => (h.lift_smooth i hz).differentiableAt le_rfl)
    h.lift_integrable,upper,lower,upper,lower,wall,time_flux,time_flux,wall_flux]
  rw [show Chart.dir (box hab.le) = 1 from rfl,
    normal_flux _ _ _ _ _ r (.inr ⟨rfl,rfl⟩),normal_flux _ _ _ _ _ l (.inl ⟨rfl,rfl⟩)]
  rfl

end Kasumi.Impact.Apex
#print axioms Kasumi.Impact.Apex.chart_smooth
#print axioms Kasumi.Impact.Apex.Regular.test
#print axioms Kasumi.Impact.Apex.Regular.lift_smooth
#print axioms Kasumi.Impact.Apex.Regular.lift_integrable
#print axioms Kasumi.Impact.Apex.Regular.lift_eq
#print axioms Kasumi.Impact.Apex.Regular.rate
#print axioms Kasumi.Impact.Apex.ae_reference
#print axioms Kasumi.Impact.Apex.ae_footprint
#print axioms Kasumi.Impact.Apex.Regular.rate_ae
#print axioms Kasumi.Impact.Apex.Regular.integrable
#print axioms Kasumi.Impact.Apex.Regular.flux_eq
#print axioms Kasumi.Impact.Apex.gauss
