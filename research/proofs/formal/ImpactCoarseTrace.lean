import ImpactCoarsePacking

/-! A mixed cell of volume V and normal width H in a Cartesian mesh
occupies at least δ V / H in any sufficiently thin one-sided slice of
thickness δ abutting the shock. The same test works for more general
cells. It bounds the total mixed volume without requiring any two
columns to have the same face positions. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge MeasureTheory Finset Filter
open scoped Topology

def Mixed (x : ℝ) (μ : Measure Vec) : Prop :=
  0 < μ.real (Plane x) ∧ 0 < μ.real (Plane x)ᶜ

def SliceTest (x H : ℝ) (μ : Measure Vec) : Prop :=
  Mixed x μ → ∀ᶠ δ in 𝓝[>] (0:ℝ),
    δ * μ.real Set.univ ≤ H * μ.real (band x (x+δ))

variable {μ : Measure Vec} {l r x H δ : ℝ}

theorem finite_slab (l r : ℝ) : IsFiniteMeasure (slab l r) := by
  constructor
  rw [slab,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
  exact isCompact_Icc.measure_lt_top

theorem thin_slice (l r x : ℝ) (hd : 0 < δ) :
    (slab l r).real (band x (x+δ)) ≤ δ := by
  letI := finite_slab x (x+δ)
  have he := smaller_volume (s := Set.univ) (band_submeasure l r x (x+δ))
  rwa [measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter,
    slab_volume (le_add_of_nonneg_right hd.le),add_sub_cancel_left] at he

theorem cuts_box {B : Base} (hm : Mixed x (box B l r)) : l < x ∧ x < r := by
  constructor
  · apply lt_of_not_ge
    intro he
    have hz : ∀ᵐ p ∂box B l r, p ∉ Plane x :=
      ae_mono (box_sub B) ((slab_ae l r).mono fun _ h => not_le.mpr (he.trans_lt h.1))
    have hh : (box B l r) (Plane x) = 0 := by simpa only [not_not] using ae_iff.mp hz
    exact hm.1.ne' (by rw [Measure.real,hh,ENNReal.toReal_zero])
  apply lt_of_not_ge
  intro he
  have hz : ∀ᵐ p ∂box B l r, p ∈ Plane x :=
    ae_mono (box_sub B) ((slab_ae l r).mono fun _ h => h.2.1.trans he)
  have hh : (box B l r) (Plane x)ᶜ = 0 := ae_iff.mp hz
  exact hm.2.ne' (by rw [Measure.real,hh,ENNReal.toReal_zero])

theorem box_test (B : Base) (hw : r-l ≤ H) (x : ℝ) : SliceTest x H (box B l r) := by
  intro hm
  obtain ⟨hl,hr⟩ := cuts_box hm
  have hh := (sub_pos.mpr (hl.trans hr)).trans_le hw
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hr)] with δ hd
  have ha : x ≤ x+δ := le_add_of_nonneg_right hd.1.le
  have hb : x+δ ≤ r := by linarith only [hd.2]
  letI := finite_slab l r
  letI := isFiniteMeasure_of_le _ (box_sub (l := l) (r := r) B)
  let s := band x (x+δ)
  have he : box B x (x+δ) ≤ (box B l r).restrict s := by
    have h₁ : ∀ᵐ p ∂box B x (x+δ), p ∈ s :=
      ae_mono (box_sub B) ((slab_ae x (x+δ)).mono fun _ h => ⟨h.1.le,h.2.1⟩)
    have h₂ : box B x (x+δ) ≤ box B l r :=
      Measure.restrict_mono_measure (slab_mono hl.le hb) _
    exact (Measure.restrict_eq_self_of_ae_mem h₁).symm.le.trans
      (Measure.restrict_mono_measure h₂ _)
  have hv := smaller_volume (s := Set.univ) he
  rw [measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter,
    box_volume B ha,add_sub_cancel_left] at hv
  rw [box_volume B (hl.trans hr).le]
  have hg : 0 ≤ area B := mul_nonneg (sub_nonneg.mpr B.tall) (sub_nonneg.mpr B.deep)
  calc
    _ = (r-l) * (δ * area B) := by ring
    _ ≤ H * (δ * area B) := mul_le_mul_of_nonneg_right hw (mul_nonneg hd.1.le hg)
    _ ≤ _ := mul_le_mul_of_nonneg_left hv hh.le

variable {C : Type*} [Fintype C] {m : C → Measure Vec}

def crossed (x : ℝ) (m : C → Measure Vec) : Finset C := by
  classical
  exact univ.filter (fun j => Mixed x (m j))

theorem mem_crossed {j : C} : j ∈ crossed x m ↔ Mixed x (m j) := by
  classical
  simp [crossed]

theorem real_partition [IsFiniteMeasure μ] (hp : μ = ∑ j, m j) (s : Set Vec) :
    μ.real s = ∑ j, (m j).real s := by
  have hf (j : C) : IsFiniteMeasure (m j) := isFiniteMeasure_of_le μ (piece_le hp j)
  rw [hp,Measure.real,Measure.finset_sum_apply,ENNReal.toReal_sum]
  · rfl
  intro j _
  letI := hf j
  exact measure_ne_top _ _

theorem crossed_budget (hp : slab l r = ∑ j, m j) (hh : 0 ≤ H)
    (hw : ∀ j, SliceTest x H (m j)) :
    (∑ j ∈ crossed x m, (m j).real Set.univ) ≤ H := by
  letI := finite_slab l r
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ j ∈ crossed x m,
      δ * (m j).real Set.univ ≤ H * (m j).real (band x (x+δ)) := by
    apply eventually_all.mpr
    intro j
    by_cases h : j ∈ crossed x m
    · exact (hw j (mem_crossed.mp h)).mono fun _ e _ => e
    exact Eventually.of_forall fun _ h' => False.elim (h h')
  obtain ⟨δ,hδ,hg⟩ := (he.and (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin)).exists
  apply le_of_mul_le_mul_left _ hg
  rw [mul_sum,mul_comm δ H]
  refine (sum_le_sum hδ).trans ?_
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hh
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => measureReal_nonneg)).trans ?_
  rw [←real_partition hp]
  exact thin_slice l r x hg

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.finite_slab
#print axioms Kasumi.Impact.Coarse.thin_slice
#print axioms Kasumi.Impact.Coarse.cuts_box
#print axioms Kasumi.Impact.Coarse.box_test
#print axioms Kasumi.Impact.Coarse.mem_crossed
#print axioms Kasumi.Impact.Coarse.real_partition
#print axioms Kasumi.Impact.Coarse.crossed_budget
