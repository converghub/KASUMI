import ImpactRibbon

/-! For a time-dependent loss, both the physical wedge and its central seam
carry the same width factor. The two transverse coordinates have unit range. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge MeasureTheory

def duration (a e : ℝ) (f : ℝ → ℝ) (l r : Line) :=
  ∫ t in a..e, width l r t * f t

theorem footprint_time {a e : ℝ} (h : a ≤ e) (g : ℝ → ℝ) :
    (∫ y in footprint a e, g (y 0)) = ∫ t in a..e, g t := by
  let E : ℝ × (Fin 2 → ℝ) ≃ᵐ Vec :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have hp : MeasurePreserving E :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _
  have hs : E ⁻¹' footprint a e =
      Set.Icc a e ×ˢ Set.Icc (0 : Fin 2 → ℝ) 1 := by
    ext p
    rw [Set.mem_preimage,footprint_iff,Set.mem_prod]
    constructor
    · rintro ⟨ht,h₁,h₂⟩
      refine ⟨ht,?_,?_⟩ <;> intro i <;> fin_cases i
      · exact h₁.1
      · exact h₂.1
      · exact h₁.2
      · exact h₂.2
    rintro ⟨ht,hu,hv⟩
    exact ⟨ht,⟨hu 0,hv 0⟩,⟨hu 1,hv 1⟩⟩
  rw [← hp.setIntegral_preimage_emb E.measurableEmbedding,hs,Measure.volume_eq_prod,
    ← Measure.prod_restrict,intervalIntegral.integral_of_le h,← integral_Icc_eq_integral_Ioc]
  change (∫ p : ℝ × (Fin 2 → ℝ), g p.1 ∂(volume.restrict (Set.Icc a e)).prod
    (volume.restrict (Set.Icc 0 1))) = _
  rw [integral_fun_fst]
  simp [Measure.real,Real.volume_Icc_pi]

theorem bulk_time {a e : ℝ} {l r : Line} (h : a ≤ e) (ho : Ordered a e l r)
    {f : ℝ → ℝ} (hf : Continuous f) :
    bulk a e l r (fun z => f (z 0)) = duration a e f l r := by
  have hc : Continuous (fun z : X => f (z 0)) := hf.comp (continuous_apply 0)
  rw [fibres ho hc,duration,← footprint_time h]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  change (∫ _ in Set.Icc (pos l (y 0)) (pos r (y 0)), f (y 0)) = _
  rw [setIntegral_const,Real.volume_real_Icc_of_le (ho _ ((footprint_iff y).mp hy).1)]
  rfl

theorem joint_time {a e : ℝ} (h : a ≤ e) (l r : Line) :
    seamArea a e (fun _ => 1) l r = duration a e 1 l r :=
  footprint_time h (fun t => width l r t * 1)

theorem duration_pair {f : ℝ → ℝ} (hf : Continuous f) (a e : ℝ) (l m r : Line)
    (ρ η c : ℝ) (h : ∀ t, ρ * width l m t + η * width m r t = c) :
    ρ * duration a e f l m + η * duration a e f m r = c * ∫ t in a..e, f t := by
  have hi (u v : Line) : IntervalIntegrable (fun t => width u v t * f t) volume a e := by
    apply Continuous.intervalIntegrable
    unfold width pos
    fun_prop
  unfold duration
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hi l m).const_mul ρ) ((hi m r).const_mul η)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [← mul_assoc,← add_mul,h]

theorem drift_integral (d : Setup) (a e : ℝ) :
    (∫ t in a..e, drift d t ^ 2) = (drift d a ^ 2 - drift d e ^ 2) / 2 := by
  have hd (t : ℝ) : HasDerivAt (fun u => -(drift d u ^ 2) / 2) (drift d t ^ 2) t := by
    have hv := ((hasDerivAt_id' t).const_sub d.start).exp.const_mul d.W
    apply ((hv.pow 2).neg.div_const 2).congr_deriv
    unfold drift
    norm_num
    ring
  have hc : Continuous (fun t => drift d t ^ 2) := by unfold drift; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable a e)]
  ring

theorem drift_integral_pos (d : Setup) {a e : ℝ} (h : a < e) :
    0 < ∫ t in a..e, drift d t ^ 2 := by
  apply intervalIntegral.integral_pos h
  · unfold drift
    fun_prop
  · exact fun _ _ => sq_nonneg _
  · exact ⟨a,⟨le_rfl,h.le⟩,sq_pos_of_pos (drift_pos d a)⟩

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.footprint_time
#print axioms Kasumi.Impact.Film.bulk_time
#print axioms Kasumi.Impact.Film.joint_time
#print axioms Kasumi.Impact.Film.duration_pair
#print axioms Kasumi.Impact.Film.drift_integral
#print axioms Kasumi.Impact.Film.drift_integral_pos
