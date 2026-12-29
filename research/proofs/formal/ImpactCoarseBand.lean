import ImpactCoarseExistence

/-! A grid need not be aligned. All pure-side cells are free for the
normal kinetic defect. If only one band meets the wave, its sharp cost
bounds the whole mesh. For independently cut oblique cells a two-sided
diameter estimate still follows by pooling the mixed pieces. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge MeasureTheory Finset

variable {f : Frame} {μ ν : Measure Vec} {D : Front} {x a b l r : ℝ}

theorem jump_mono (D : Front) (hl : 0 ≤ l) (hr : 0 ≤ r) (ha : l ≤ a) (hb : r ≤ b) :
    jumpCost D l r ≤ jumpCost D a b := by
  rcases (add_nonneg hl hr).eq_or_lt with e|e
  · obtain ⟨rfl,rfl⟩ := (add_eq_zero_iff_of_nonneg hl hr).mp e.symm
    simpa only [jumpCost,mul_zero,zero_mul,zero_div] using jump_nonneg D ha hb
  have hx := cutMass_pos D hl hr e
  have hy := cutMass_pos D (hl.trans ha) (hr.trans hb) (e.trans_le (add_le_add ha hb))
  apply div_le_div_of_nonneg_right _ zero_le_two
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [div_le_div_iff₀ hx hy]
  have hp := D.left
  have hq := D.right
  have hi : 0 ≤ D.a ^ 2 * D.b * a * l * (b-r) := by
    have := sub_nonneg.mpr hb
    have := hl.trans ha
    positivity
  have hj : 0 ≤ D.a * D.b ^ 2 * b * r * (a-l) := by
    have := sub_nonneg.mpr ha
    have := hr.trans hb
    positivity
  unfold cutMass
  linear_combination hi + hj

def band (a b : ℝ) := {p : Vec | p 0 ∈ Set.Icc a b}

def InBand (x a b : ℝ) (μ : Measure Vec) :=
  (∀ᵐ p ∂μ, p 0 ≤ x) ∨ (∀ᵐ p ∂μ, x < p 0) ∨ (∀ᵐ p ∂μ, p ∈ band a b)

def Width (k : Axis) (h : ℝ) (μ : Measure Vec) :=
  ∃ l r : ℝ, r-l ≤ h ∧ ∀ᵐ p ∂μ, p k ∈ Set.Icc l r

theorem band_measurable (a b : ℝ) : MeasurableSet (band a b) :=
  measurableSet_Icc.preimage (measurable_pi_apply _)

theorem width_band {h : ℝ} (hw : Width 0 h μ) (x : ℝ) : InBand x (x-h) (x+h) μ := by
  obtain ⟨l,r,he,hp⟩ := hw
  rcases le_or_gt r x with hr|hr
  · exact Or.inl (hp.mono fun _ k => k.2.trans hr)
  rcases lt_or_ge x l with hl|hl
  · exact Or.inr (Or.inl (hp.mono fun _ k => hl.trans_le k.1))
  refine Or.inr (Or.inr ?_)
  filter_upwards [hp] with p h
  exact ⟨le_trans (by linarith only [hr,he]) h.1,h.2.trans (by linarith only [hl,he])⟩

theorem band_variance (hm : Moments f μ) (hc : Cut f μ 0 D (Plane x))
    (hb : InBand x a b μ) :
    variance f μ 0 = variance f (μ.restrict (band a b)) 0 := by
  have hr := moments_mono hm (Measure.restrict_le_self (s := band a b))
  rcases hb with h|h|h
  · have hz : ∀ᵐ p ∂μ, f.v 0 p = D.u := by
      filter_upwards [hc.states,h] with _ hs hp
      exact (hs.1 hp).2
    rw [one_velocity hm 0 D.u hz,one_velocity hr 0 D.u (ae_restrict_of_ae hz)]
  · have hz : ∀ᵐ p ∂μ, f.v 0 p = D.v := by
      filter_upwards [hc.states,h] with _ hs hp
      exact (hs.2 (not_le.mpr hp)).2
    rw [one_velocity hm 0 D.v hz,one_velocity hr 0 D.v (ae_restrict_of_ae hz)]
  rw [Measure.restrict_eq_self_of_ae_mem h]

theorem band_submeasure (l r a b : ℝ) :
    (slab l r).restrict (band a b) ≤ slab a b := by
  rw [slab,Measure.restrict_restrict (band_measurable a b)]
  apply Measure.restrict_mono _ le_rfl
  intro p hp
  exact (footprint_iff _).mpr ⟨hp.1,((footprint_iff _).mp hp.2).2⟩

theorem smaller_volume {s : Set Vec} [IsFiniteMeasure μ] (he : ν ≤ μ) :
    ν.real s ≤ μ.real s :=
  ENNReal.toReal_mono (measure_ne_top _ _) (he s)

variable {C : Type*} [Fintype C] {m : C → Measure Vec}

theorem partition_axis (h : Moments f μ) (hm : μ = ∑ j, m j) (k : Axis) :
    (∑ j, variance f (m j) k) ≤ variance f μ k := by
  rw [refine_axis h hm]
  exact sum_le_sum fun j _ => le_add_of_nonneg_right (drop_nonneg h hm j k)

theorem band_cost (h : Moments f (slab l r)) (hc : Cut f (slab l r) 0 D (Plane x))
    (hm : slab l r = ∑ j, m j) (ha : a ≤ x) (hb : x ≤ b)
    (hs : ∀ j, InBand x a b (m j)) :
    (∑ j, variance f (m j) 0) ≤ jumpCost D (x-a) (b-x) := by
  have eqn (j : C) := band_variance (moments_piece h hm j)
    (cut_mono hc (piece_le hm j)) (hs j)
  let μ := (slab l r).restrict (band a b)
  have hμ : μ = ∑ j, (m j).restrict (band a b) := by
    unfold μ
    rw [hm,←Measure.sum_fintype,Measure.restrict_sum _ (band_measurable a b),Measure.sum_fintype]
  have hle : μ ≤ slab l r := Measure.restrict_le_self
  have hp : μ ≤ slab a b := band_submeasure _ _ _ _
  haveI : IsFiniteMeasure (slab a b) := by
    constructor
    rw [slab,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact isCompact_Icc.measure_lt_top
  have hv := slab_cut_volumes ha hb
  simp only [eqn]
  refine (partition_axis (moments_mono h hle) hμ 0).trans ?_
  rw [cut_variance (moments_mono h hle) (cut_mono hc hle)]
  exact jump_mono D measureReal_nonneg measureReal_nonneg
    ((smaller_volume hp).trans_eq hv.1) ((smaller_volume hp).trans_eq hv.2)

theorem common_band_bound (h : Moments f (slab l r)) (hc : Cut f (slab l r) 0 D (Plane x))
    (hm : slab l r = ∑ j, m j) (ha : a ≤ x) (hb : x ≤ b)
    (hs : ∀ j, InBand x a b (m j)) :
    (∑ j, variance f (m j) 0) ≤ peak D * (b-a) := by
  refine (band_cost h hc hm ha hb hs).trans ?_
  have hp := jump_bound D (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  rwa [show x-a+(b-x) = b-a by ring] at hp

theorem oblique_bound (h : Moments f (slab l r)) (hc : Cut f (slab l r) 0 D (Plane x))
    (hm : slab l r = ∑ j, m j) {H : ℝ} (hh : 0 ≤ H) (hs : ∀ j, Width 0 H (m j)) :
    (∑ j, variance f (m j) 0) ≤ jumpCost D H H := by
  have he := band_cost h hc hm (sub_le_self x hh) (le_add_of_nonneg_right hh)
    (fun j => width_band (hs j) x)
  rwa [sub_sub_cancel,add_sub_cancel_left] at he

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.jump_mono
#print axioms Kasumi.Impact.Coarse.band_measurable
#print axioms Kasumi.Impact.Coarse.width_band
#print axioms Kasumi.Impact.Coarse.band_variance
#print axioms Kasumi.Impact.Coarse.band_submeasure
#print axioms Kasumi.Impact.Coarse.smaller_volume
#print axioms Kasumi.Impact.Coarse.partition_axis
#print axioms Kasumi.Impact.Coarse.band_cost
#print axioms Kasumi.Impact.Coarse.common_band_bound
#print axioms Kasumi.Impact.Coarse.oblique_bound
