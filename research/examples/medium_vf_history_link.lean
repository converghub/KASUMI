import medium_vf_history
import medium_vf_shock_heat

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.HeatPath
open Set Filter
open scoped Topology NNReal


variable {a b : ℝ}

theorem layer_first_law {M κ : ℝ} (hM : 1 < M) (hκ : 0 < κ) (hab : a ≤ b) :
    FirstLaw a b 1 (Shock.vol M κ) (Shock.slope M κ)
      (fun r => Shock.internalE M (Shock.vol M κ r))
      (fun r => κ * Shock.slope M κ r ^ 2 / Shock.vol M κ r) := by
  refine ⟨hab,fun t _ => Shock.vol_pos hM κ t,fun t _ => Shock.vol_rate hM hκ t,?_,?_⟩
  · intro t _
    have hv := Shock.vol_pos hM κ t
    refine ((Shock.internal_rate M _).comp t (Shock.vol_rate hM hκ t)).congr_deriv ?_
    rw [← Shock.traction_eq hM hκ t]
    unfold Shock.gasP Shock.adiabatic
    field_simp
    ring
  · have hv : Continuous (Shock.vol M κ) := continuous_iff_continuousAt.mpr
      fun r => (Shock.vol_rate hM hκ r).continuousAt
    exact ((Shock.heat_continuous hM hκ).div hv fun r => (Shock.vol_pos hM κ r).ne').continuousOn

variable {n : ℕ} {S : Model n} {x : ℝ → Phase n} {z : Phase n} {β s : ℝ}

def source (S : Model n) (x : ℝ → Phase n) (i : Fin (n+1)) (t : ℝ) :=
  S.κ i * D (x t) i ^ 2 / V (x t) i

theorem cell_first_law (hx : Evolution S z β s x) (ha : 0 ≤ a) (hab : a ≤ b)
    (i : Fin (n+1)) :
    FirstLaw a b 1 (fun t => V (x t) i) (fun t => D (x t) i)
      (fun t => internal (x t) i) (source S x i) := by
  have p := hx.allTime b (ha.trans hab)
  have h (t) (ht : t ∈ Icc a b) := p.2 t ⟨ha.trans ht.1,ht.2⟩
  refine ⟨hab,fun t ht => ((h t ht).1 i).1,fun t ht => V_rate S (h t ht).2 i,?_,?_⟩
  · intro t ht
    have hv := ((h t ht).1 i).1
    refine (internal_rate S (h t ht).1 (h t ht).2 i).congr_deriv ?_
    unfold source internal pressure therm
    field_simp
    ring
  · have cx : ContinuousOn x (Icc a b) := fun r hr =>
      (h r hr).2.continuousAt.continuousWithinAt
    have cd : ContinuousOn (fun r => D (x r) i) (Icc a b) :=
      (smooth_jump (f := H) (fun j => (contDiff_apply ℝ ℝ j).comp contDiff_snd.snd.fst)
        i).continuous.comp_continuousOn cx
    exact (continuousOn_const.mul (cd.pow 2)).div ((smooth_v i).continuous.comp_continuousOn cx)
      (fun r hr => ((h r hr).1 i).1.ne')

/-- Compare an endpoint diagnostic to the gas term in the five-power
ledger. Every other channel retains its original definition. -/
theorem cell_bias (hx : Evolution S z β s x) (hb : 0 ≤ b) :
    (∑ i, (K (x b) i - K z i) / V (x b) i) - warmed S x b b =
      ∑ i, ∫ t in (0:ℝ)..b, (V (x t) i / V (x b) i - 1) * source S x i t := by
  have path := hx.allTime b hb
  have hi (i) := cell_first_law hx le_rfl hb i
  have hw : warmed S x b b = ∑ i, ∫ t in (0:ℝ)..b, source S x i t := by
    rw [warmed,clipped_integral_eq (fun r => heatBulk S (x r)) (right_mem_Icc.mpr hb)]
    exact intervalIntegral.integral_finset_sum (f := source S x) fun i _ =>
      (hi i).source.intervalIntegrable_of_Icc hb
  rw [hw,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := history_gap (hi i)
  simp only [excess,factor,Real.rpow_one] at h
  rw [← h]
  have h0 := (hi i).pos 0 (left_mem_Icc.mpr hb)
  have ht := (hi i).pos b (right_mem_Icc.mpr hb)
  rw [← path.1]
  unfold internal
  field_simp
  ring

def bias (S : Model n) (z : Phase n) (x : ℝ → Phase n) (T t : ℝ) :=
  (∑ i, (K (x t) i - K z i) / V (x t) i) - warmed S x T t

def biasRate (z y : Phase n) :=
  -(∑ i, (K y i - K z i) * D y i / V y i ^ 2)

theorem bias_rate (hx : Evolution S z β s x) {t T : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (bias S z x T) (biasRate z (x t)) t := by
  have p := hx.allTime T (ht.1.trans ht.2)
  have hv (i) := ((p.2 t ht).1 i).1.ne'
  have hk := (p.2 t ht).2
  refine ((HasDerivAt.sum (A := fun i u => (K (x u) i - K z i) / V (x u) i)
    (fun i _ => ((K_rate S hk i).sub_const (K z i)).div (V_rate S hk i) (hv i))).sub
      (warmed_rate S p ht)).congr_deriv ?_
  unfold biasRate heatBulk
  rw [← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have := hv i
  field_simp
  ring

theorem bias_value (hx : Evolution S z β s x) {t T : ℝ} (ht : t ∈ Icc 0 T) :
    bias S z x T t =
      ∑ i, ∫ r in (0:ℝ)..t, (V (x r) i / V (x t) i - 1) * source S x i r := by
  rw [bias,← cell_bias hx ht.1,warmed_eq S ht,warmed_eq S (right_mem_Icc.mpr ht.1)]

/-- A sign test on the endpoints and a rate enclosure on the slab suffice.
The orientation is +1 for an upward crossing and -1 for a downward one. -/
theorem bias_crossing (hx : Evolution S z β s x) {T σ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hs : σ ≠ 0)
    (hl : σ * bias S z x T a < 0) (hr : 0 < σ * bias S z x T b)
    (hd : ∀ t ∈ Ioo a b, 0 < σ * biasRate z (x t)) :
    ∃! t, t ∈ Icc a b ∧ bias S z x T t = 0 := by
  let f := fun t => σ * bias S z x T t
  have df (t) (ht : t ∈ Icc a b) : HasDerivAt f (σ * biasRate z (x t)) t :=
    (bias_rate hx (show t ∈ Icc 0 T from ⟨ha.trans ht.1,ht.2.trans hb⟩)).const_mul σ
  have hc : ContinuousOn f (Icc a b) := fun t ht => (df t ht).continuousAt.continuousWithinAt
  have hm : StrictMonoOn f (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc ?_
    intro t ht
    rw [(df t (interior_subset ht)).deriv]
    rw [interior_Icc] at ht
    exact hd t ht
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab hc (show (0:ℝ) ∈ Icc (f a) (f b) from
    ⟨hl.le,hr.le⟩)
  refine ⟨t,⟨ht,(mul_eq_zero.mp he).resolve_left hs⟩,?_⟩
  intro w hw
  exact hm.injOn hw.1 ht (by rw [he]; exact mul_eq_zero_of_right σ hw.2)

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.HeatPath
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.HeatPath.layer_first_law
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.HeatPath.cell_first_law
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.HeatPath.cell_bias
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.HeatPath.bias_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.HeatPath.bias_value
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.HeatPath.bias_crossing
