import medium_ribbon
import medium_ribbon_trace
import medium_duo_motion
import medium_source

/-! One inlet direction accelerates the shear and every transverse strip
from rest. The four losses use the original four observations. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

def mixedMode := streamEmbed (vec2 0 1) + streamAll

variable (R : Ribbon streamL)

def mixedPulse (M : ℝ) := weighted (launched (traced R) M 0 mixedMode)

theorem mixed_pick : R.pick mixedMode = vec2 0 1 := by
  have he : streamPick mixedMode = vec2 0 1 := by
    rw [mixedMode,map_add,stream_pick_embed,stream_all_pick,add_zero]
  have hv (x : Vec) := (R.vertical mixedMode x).symm.trans (stream_vertical mixedMode x)
  have h0 := hv (Benchmark.point 0 0)
  have h1 := hv (Benchmark.point 1 0)
  norm_num [he,duo_value,Benchmark.point,profile,vec2_zero,vec2_one] at h0 h1
  ext i
  fin_cases i
  · change R.pick mixedMode 0 = 0
    linarith only [h0,h1]
  · change R.pick mixedMode 1 = 1
    linarith only [h0,h1]

theorem mixed_tail (n : ℕ) : mixedMode (n+2) = (1/2 : ℝ)^n := by
  simp [mixedMode,stream_embed_tail,stream_all_tail]

theorem mixed_load (M : ℝ) :
    applied (mixedPulse R M) 0 0 = gram streamL lake (Reaction.push (incident M) • mixedMode) := by
  rw [mixedPulse,weighted_applied,map_zero]
  simp [applied,launched,pulse,traced,Port.load,Port.drag]

theorem mixed_loss (M : ℝ) (i : Fin 4) (v : Ocean) :
    ((mixedPulse R M).ports i).loss v = ⟪channel i,R.pick v⟫^2 := by
  simp only [mixedPulse,weighted,massPort,launched,traced,tracePort,Port.loss,
    integral_dirac,trace_probe]

theorem mixed_shock (M : ℝ) (v : Ocean) :
    (mixedPulse R M).inlet.shock v =
      Reaction.heat (incident M - ⟪gram streamL lake mixedMode,v⟫) := by
  simp only [mixedPulse,weighted,massPort,launched,traced,pulse,Port.shock,
    integral_dirac,inner_zero_right,add_zero]

variable {M : ℝ} {x : ℝ → State Ocean}
  (hx : ∀ t : ℝ, 0 ≤ t → OrdinaryMotion (mixedPulse R M) 0 0 t x)

include hx in
theorem mixed_acceleration :
    HasDerivAt (fun t => (x t).2.1) (Reaction.push (incident M) • mixedMode) 0 := by
  obtain ⟨a,hd,ha⟩ := ((hx 0 le_rfl).2 0 ⟨le_rfl,le_rfl⟩).2.2.1
  rw [(hx 0 le_rfl).1] at ha
  apply hd.congr_deriv
  apply gram_inj streamL lake stream_visible
  apply ext_inner_right ℝ
  intro w
  rw [gram_inner,← mixed_load R M]
  have h : ordinary streamL lake a w + work streamL lake 0 w =
      ⟪applied (mixedPulse R M) 0 0,w⟫ := ha w
  simpa [ribbon_work R] using h

theorem mixed_active (hM : 1 < M) (n : ℕ) :
    0 < displ streamL (Reaction.push (incident M) • mixedMode) (Benchmark.point (ribbonCenter n) 0) 2 := by
  rw [stream_probe,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mixed_tail]
  exact mul_pos (ribbon_weight_pos n) (mul_pos (prescribed hM).2.2 (by positivity))

theorem mixed_response (hM : 1 < M) (i : Fin 4) :
    0 < ⟪channel i,R.pick (Reaction.push (incident M) • mixedMode)⟫ := by
  rw [map_smul,mixed_pick,real_inner_smul_right]
  apply mul_pos (prescribed hM).2.2
  fin_cases i <;> norm_num [channel,vec2_work,vec2_zero,vec2_one]

/-- A transverse component alone changes the inlet reading. -/
theorem mixed_coupling : 0 < ⟪gram streamL lake mixedMode,streamAll⟫ := by
  have hn : streamAll ≠ 0 := by
    intro he
    have h := stream_all_tail 0
    rw [he] at h
    norm_num at h
  have hp : 0 < ⟪gram streamL lake streamAll,streamAll⟫ := by
    refine lt_of_le_of_ne ?_ (fun h => hn (gram_self_zero _ _ stream_visible streamAll h.symm))
    rw [gram_inner,ordinary_form,real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (mass_lower streamL lake streamAll)
  have hz : ordinary streamL lake (streamEmbed (vec2 0 1)) streamAll = 0 := by
    rw [ordinary_integral]
    apply integral_eq_zero_of_ae
    filter_upwards with p
    simp only [stream_unit,Fin.sum_univ_three,duo_value,stream_vertical,stream_all_pick]
    simp [duo_value]
  rw [mixedMode,map_add,inner_add_left,gram_inner,hz,zero_add]
  exact hp

theorem early_gain {t : ℝ} {y d : ℝ → ℝ} (ht : 0 < t) (hz : y 0 = 0)
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt y (d s) s)
    (hn : ∀ s, 0 ≤ d s) (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < d s) : 0 < y t := by
  obtain ⟨r,hr,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  let b := min t (r/2)
  have hb : 0 < b := lt_min ht (half_pos hr)
  have hbt : b ≤ t := min_le_left _ _
  have he : 0 < y b := rises hb hz (fun s hs => hd s ⟨hs.1,hs.2.trans hbt⟩)
    (fun s hs => hu ⟨hs.1,hs.2.trans_le ((min_le_right _ _).trans (half_le_self hr.le))⟩)
  exact he.trans_le (grows (d:=d) (fun s hs => ⟨hd s hs,hn s⟩)
    ⟨hb.le,hbt⟩ (right_mem_Icc.mpr ht.le) hbt)

include hx in
theorem mixed_five (hM : 1 < M) {t : ℝ} (ht : 0 < t) : Five (x t).2.2 := by
  have h0 := (hx 0 le_rfl).1
  have hd := fun s (hs : s ∈ Icc 0 t) => ((hx t ht.le).2 s hs).2.2.2
  have ha := mixed_acceleration R hx
  let S := mixedPulse R M
  constructor
  · intro i
    refine early_gain (y:=fun s => (x s).2.2.1 i)
      (d:=fun s => factor S (x s).2.2 * (S.ports i).loss (x s).2.1)
      ht (by simp [h0,start]) (fun s hs => hasDerivAt_pi.mp (first_rate (hd s hs)) i)
      (fun s => mul_nonneg (factor_positive S _).le (Port.loss_nonneg _ _)) ?_
    have hu : HasDerivAt (fun s => ⟪channel i,R.pick (x s).2.1⟫)
        ⟪channel i,R.pick (Reaction.push (incident M) • mixedMode)⟫ 0 :=
      (innerSL ℝ (channel i)).hasFDerivAt.comp_hasDerivAt 0
        (R.pick.hasFDerivAt.comp_hasDerivAt 0 ha)
    obtain ⟨r,hr,h⟩ := below_zero hu.neg (by simp [h0,start]) (neg_neg_of_pos (mixed_response R hM i))
    apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
    refine ⟨r,hr,fun s hs => mul_pos (factor_positive S _) ?_⟩
    rw [show S = mixedPulse R M from rfl,mixed_loss]
    exact sq_pos_of_pos (neg_neg_iff_pos.mp (h s hs))
  · refine early_gain (y:=fun s => (x s).2.2.2.1)
      (d:=fun s => S.inlet.shock (x s).2.1) ht (by simp [h0,start])
      (fun s hs => first_rate (second_rate (hd s hs))) (fun _ => Port.shock_nonneg _ _) ?_
    have hc : ContinuousAt (fun s => ⟪gram streamL lake mixedMode,(x s).2.1⟫) 0 :=
      continuousAt_const.inner ha.continuousAt
    have hb := hc.eventually (gt_mem_nhds
      (show ⟪gram streamL lake mixedMode,(x 0).2.1⟫ < incident M by
        rw [h0]; simpa [start] using (prescribed hM).1))
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds] with s hs
    rw [show S = mixedPulse R M from rfl,mixed_shock]
    exact Reaction.heat_strict (sub_pos.mpr hs)

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.mixed_pick
#print axioms Kasumi.FreeBoundary.Medium.mixed_tail
#print axioms Kasumi.FreeBoundary.Medium.mixed_load
#print axioms Kasumi.FreeBoundary.Medium.mixed_loss
#print axioms Kasumi.FreeBoundary.Medium.mixed_shock
#print axioms Kasumi.FreeBoundary.Medium.mixed_acceleration
#print axioms Kasumi.FreeBoundary.Medium.mixed_active
#print axioms Kasumi.FreeBoundary.Medium.mixed_response
#print axioms Kasumi.FreeBoundary.Medium.mixed_coupling
#print axioms Kasumi.FreeBoundary.Medium.early_gain
#print axioms Kasumi.FreeBoundary.Medium.mixed_five
