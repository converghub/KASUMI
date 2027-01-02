import medium_swell_limits
import medium_swell_reduce

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

theorem swell_loss (M : ℝ) (i : Fin 4) (v : Ocean) :
    ((swell M).ports i).loss v = ⟪channel i,streamPick v⟫^2 := by
  simp only [swell,weighted,massPort,swellBase,swellPort,Port.loss,integral_dirac,swell_channel]

theorem swell_shock (M : ℝ) (v : Ocean) :
    (swell M).inlet.shock v = Reaction.heat (incident M - ⟪gram swellL lake swellMode,v⟫) := by
  simp only [swell,weighted,massPort,swellBase,pulse,Port.shock,
    integral_dirac,inner_zero_right,add_zero]

theorem swell_response {M : ℝ} (hM : 1 < M) (i : Fin 4) :
    0 < ⟪channel i,streamPick (Reaction.push (incident M) • swellMode)⟫ := by
  rw [map_smul,swell_pick,real_inner_smul_right]
  apply mul_pos (prescribed hM).2.2
  fin_cases i <;> norm_num [channel,vec2_work,vec2_zero,vec2_one]

theorem swell_direction : 0 < swellRead swellMode := by
  have hn : swellMode ≠ 0 := by
    intro he
    have h := transverse_read
    rw [swellRead,he,map_zero,inner_zero_left] at h
    exact zero_ne_one h
  refine lt_of_le_of_ne ?_ (fun h => hn (gram_self_zero _ _ swell_visible swellMode h.symm))
  rw [swellRead,gram_inner]
  exact ordinary_positive _ _ _

variable {M : ℝ} {x : ℝ → State Ocean}
    (hx : ∀ t : ℝ, 0 ≤ t → OrdinaryMotion (swell M) 0 0 t x)
include hx in
theorem swell_acceleration :
    HasDerivAt (fun t => (x t).2.1) (Reaction.push (incident M) • swellMode) 0 := by
  obtain ⟨a,hd,ha⟩ := ((hx 0 le_rfl).2 0 ⟨le_rfl,le_rfl⟩).2.2.1
  rw [(hx 0 le_rfl).1] at ha
  apply hd.congr_deriv
  apply gram_inj swellL lake swell_visible
  have he : applied (swell M) 0 0 = gram swellL lake (Reaction.push (incident M) • swellMode) := by
    rw [swell_load]
    simp [swellPush,swellRead]
  apply ext_inner_right ℝ
  intro w
  rw [gram_inner,← he]
  have h : ordinary swellL lake a w + work swellL lake 0 w =
      ⟪applied (swell M) 0 0,w⟫ := ha w
  rwa [← stress_work _ _ (rest_good _ _),swell_stress_zero,inner_zero_left,add_zero] at h

include hx in
theorem swell_five (hM : 1 < M) {t : ℝ} (ht : 0 < t) : Five (x t).2.2 := by
  have h0 := (hx 0 le_rfl).1
  have hd := fun s (hs : s ∈ Icc 0 t) => ((hx t ht.le).2 s hs).2.2.2
  have ha := swell_acceleration hx
  let S := swell M
  constructor
  · intro i
    refine early_gain (y:=fun s => (x s).2.2.1 i)
      (d:=fun s => factor S (x s).2.2 * (S.ports i).loss (x s).2.1)
      ht (by simp [h0,start]) (fun s hs => hasDerivAt_pi.mp (first_rate (hd s hs)) i)
      (fun s => mul_nonneg (factor_positive S _).le (Port.loss_nonneg _ _)) ?_
    have hu : HasDerivAt (fun s => ⟪channel i,streamPick (x s).2.1⟫)
        ⟪channel i,streamPick (Reaction.push (incident M) • swellMode)⟫ 0 :=
      (innerSL ℝ (channel i)).hasFDerivAt.comp_hasDerivAt 0
        (streamPick.hasFDerivAt.comp_hasDerivAt 0 ha)
    obtain ⟨r,hr,h⟩ := below_zero hu.neg (by simp [h0,start]) (neg_neg_of_pos (swell_response hM i))
    apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
    refine ⟨r,hr,fun s hs => mul_pos (factor_positive S _) ?_⟩
    rw [show S = swell M from rfl,swell_loss]
    exact sq_pos_of_pos (neg_neg_iff_pos.mp (h s hs))
  · refine early_gain (y:=fun s => (x s).2.2.2.1)
      (d:=fun s => S.inlet.shock (x s).2.1) ht (by simp [h0,start])
      (fun s hs => first_rate (second_rate (hd s hs))) (fun _ => Port.shock_nonneg _ _) ?_
    have hc : ContinuousAt (fun s => ⟪gram swellL lake swellMode,(x s).2.1⟫) 0 :=
      continuousAt_const.inner ha.continuousAt
    have hb := hc.eventually (gt_mem_nhds
      (show ⟪gram swellL lake swellMode,(x 0).2.1⟫ < incident M by
        rw [h0]; simpa [start] using (prescribed hM).1))
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds] with s hs
    rw [show S = swell M from rfl,swell_shock]
    exact Reaction.heat_strict (sub_pos.mpr hs)


include hx in
theorem swell_launch (hM : 1 < M) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      (0 < streamPick (x t).1 0 ∧ 0 < streamPick (x t).1 1) ∧
      0 < incident M - swellRead (x t).2.1 ∧ incident M - swellRead (x t).2.1 < incident M := by
  have h0 := (hx 0 le_rfl).1
  have ha := swell_acceleration hx
  have hu (i : Fin 2) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < streamPick (x t).1 i := by
    let P := (EuclideanSpace.proj (𝕜:=ℝ) i).comp streamPick
    have hd := P.hasFDerivAt.comp_hasDerivAt 0 ha
    have hp : 0 < P (Reaction.push (incident M) • swellMode) := by
      change 0 < streamPick _ i
      rw [map_smul,swell_pick]
      fin_cases i <;> simpa [vec2_zero,vec2_one] using (prescribed hM).2.2
    obtain ⟨b,hb,he⟩ := below_zero hd.neg (by simp [h0,start]) (neg_neg_of_pos hp)
    apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
    refine ⟨b,hb,fun t ht => rises (y:=fun s => P (x s).1) (d:=fun s => P (x s).2.1) ht.1
      (by simp [h0,start]) (fun s hs => P.hasFDerivAt.comp_hasDerivAt s
        ((hx t ht.1.le).2 s hs).2.1)
      (fun s hs => neg_neg_iff_pos.mp (he s ⟨hs.1,hs.2.trans ht.2⟩))⟩
  have hd := (innerSL ℝ (gram swellL lake swellMode)).hasFDerivAt.comp_hasDerivAt 0 ha
  have hp : 0 < ⟪gram swellL lake swellMode,Reaction.push (incident M) • swellMode⟫ := by
    rw [real_inner_smul_right]
    exact mul_pos (prescribed hM).2.2 swell_direction
  obtain ⟨b,hb,he⟩ := below_zero hd.neg (by simp [h0,start]) (neg_neg_of_pos hp)
  have hv : ContinuousAt (fun t => swellRead (x t).2.1) 0 := hd.continuousAt
  have hh := hv.eventually (gt_mem_nhds
    (show swellRead (x 0).2.1 < incident M by simpa [swellRead,h0,start] using (prescribed hM).1))
  filter_upwards [hu 0,hu 1,hh.filter_mono nhdsWithin_le_nhds,
    Ioo_mem_nhdsGT hb] with t ha' hb' hs ht
  exact ⟨⟨ha',hb'⟩,sub_pos.mpr hs,sub_lt_self _ (neg_neg_iff_pos.mp (he t ht))⟩

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.swell_loss
#print axioms Kasumi.FreeBoundary.Medium.swell_shock
#print axioms Kasumi.FreeBoundary.Medium.swell_response
#print axioms Kasumi.FreeBoundary.Medium.swell_direction
#print axioms Kasumi.FreeBoundary.Medium.swell_acceleration
#print axioms Kasumi.FreeBoundary.Medium.swell_five
#print axioms Kasumi.FreeBoundary.Medium.swell_launch
