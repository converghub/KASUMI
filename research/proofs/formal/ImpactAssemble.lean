import ImpactEvents

/-! Measured partitions with an explicit convention at every discontinuity.
The value on a shared face is taken from the first cell. All formulas hold for
the ordinary four-dimensional volume integral of the resulting field. -/
noncomputable section
namespace Kasumi.Impact.Partition
open Coupled Wedge Set MeasureTheory

variable {s t : Set X} {f g k : Scalar}

theorem split (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hn : ∀ᵐ z ∂volume, z ∈ s → z ∉ t)
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g t volume)
    (hl : EqOn f k s) (hr : EqOn g k (t \ s)) :
    IntegrableOn k (s ∪ t) volume ∧
    (∫ z in s ∪ t, k z) = (∫ z in s, f z) + (∫ z in t, g z) := by
  have hm := ht.diff hs
  have e : t \ s =ᵐ[volume] t := by
    filter_upwards [hn] with z h
    exact propext ⟨fun h => h.1,fun hy => ⟨hy,fun hx => h hx hy⟩⟩
  have hx := hf.congr_fun hl hs
  have hy := (hg.mono_set diff_subset).congr_fun hr hm
  rw [←union_diff_self]
  refine ⟨integrableOn_union.mpr ⟨hx,hy⟩,?_⟩
  rw [setIntegral_union disjoint_sdiff_right hm hx hy,
    setIntegral_congr_fun hs hl.symm,setIntegral_congr_fun hm hr.symm,
    setIntegral_congr_set e]

variable {a b c : ℝ} {l m r : Line}

theorem thin (a b : ℝ) (m : Line) : volume (region a b m m) = 0 := by
  have ho : Ordered a b m m := fun _ _ => le_rfl
  have h := bulk_change ho (continuous_const (y := (1:ℝ)))
  have k := (region_compact ho).measure_lt_top (μ := volume)
  unfold bulk at h
  rw [setIntegral_const] at h
  apply (measureReal_eq_zero_iff k.ne).mp
  simpa [width] using h

theorem beside (hl : Ordered a b l m) (hr : Ordered a b m r) :
    region a b l r = region a b l m ∪ region a b m r := by
  ext z
  constructor
  · intro h
    rcases le_total (z 1) (pos m (z 0)) with hv|hv
    · exact Or.inl ⟨h.1,⟨h.2.1.1,hv⟩,h.2.2⟩
    exact Or.inr ⟨h.1,⟨hv,h.2.1.2⟩,h.2.2⟩
  rintro (h|h)
  · exact ⟨h.1,⟨h.2.1.1,h.2.1.2.trans (hr _ h.1)⟩,h.2.2⟩
  exact ⟨h.1,⟨(hl _ h.1).trans h.2.1.1,h.2.1.2⟩,h.2.2⟩

theorem beside_ae (a b : ℝ) (l m r : Line) :
    ∀ᵐ z ∂volume, z ∈ region a b l m → z ∉ region a b m r := by
  rw [ae_iff]
  refine measure_mono_null ?_ (thin a b m)
  intro z hz
  by_contra he
  exact hz (fun h q => he ⟨h.1,⟨q.2.1.1,h.2.1.2⟩,h.2.2⟩)

theorem across (hab : a ≤ b) (hbc : b ≤ c) (l r : Line) :
    region a c l r = region a b l r ∪ region b c l r := by
  ext z
  constructor
  · intro h
    rcases le_total (z 0) b with hv|hv
    · exact Or.inl ⟨⟨h.1.1,hv⟩,h.2⟩
    exact Or.inr ⟨⟨hv,h.1.2⟩,h.2⟩
  rintro (h|h)
  · exact ⟨⟨h.1.1,h.1.2.trans hbc⟩,h.2⟩
  exact ⟨⟨hab.trans h.1.1,h.1.2⟩,h.2⟩

theorem across_ae (a b c : ℝ) (l r : Line) :
    ∀ᵐ z ∂volume, z ∈ region a b l r → z ∉ region b c l r := by
  have h : ∀ᵐ z : X ∂volume, z 0 ≠ b :=
    Measure.ae_eval_ne (fun _ : Slot => (volume : Measure ℝ)) 0 b
  filter_upwards [h] with z hz hl hr
  exact hz (le_antisymm hl.1.2 hr.1.1)

theorem merge_space (hl : Ordered a b l m) (hr : Ordered a b m r)
    (hf : IntegrableOn f (region a b l m) volume)
    (hg : IntegrableOn g (region a b m r) volume)
    (e : ∀ z, k z = if z 1 ≤ pos m (z 0) then f z else g z) :
    IntegrableOn k (region a b l r) volume ∧
    bulk a b l r k = bulk a b l m f + bulk a b m r g := by
  unfold bulk
  rw [beside hl hr]
  apply split (region_compact hl).measurableSet (region_compact hr).measurableSet
    (beside_ae _ _ _ _ _) hf hg
  · exact fun z hz => by rw [e,if_pos hz.2.1.2]
  intro z hz
  have hm : ¬ z 1 ≤ pos m (z 0) := fun h => hz.2
    ⟨hz.1.1,⟨(hl _ hz.1.1).trans hz.1.2.1.1,h⟩,hz.1.2.2⟩
  rw [e,if_neg hm]

theorem merge_time (hab : a ≤ b) (hbc : b ≤ c) (hl : Ordered a b l r)
    (hr : Ordered b c l r) (hf : IntegrableOn f (region a b l r) volume)
    (hg : IntegrableOn g (region b c l r) volume)
    (e : ∀ z, k z = if z 0 ≤ b then f z else g z) :
    IntegrableOn k (region a c l r) volume ∧
    bulk a c l r k = bulk a b l r f + bulk b c l r g := by
  unfold bulk
  rw [across hab hbc l r]
  apply split (region_compact hl).measurableSet (region_compact hr).measurableSet
    (across_ae _ _ _ _ _) hf hg
  · exact fun z hz => by rw [e,if_pos hz.1.2]
  intro z hz
  have hm : ¬ z 0 ≤ b := fun h => hz.2 ⟨⟨hab.trans hz.1.1.1,h⟩,hz.1.2⟩
  rw [e,if_neg hm]

end Kasumi.Impact.Partition
#print axioms Kasumi.Impact.Partition.split
#print axioms Kasumi.Impact.Partition.thin
#print axioms Kasumi.Impact.Partition.beside
#print axioms Kasumi.Impact.Partition.beside_ae
#print axioms Kasumi.Impact.Partition.across
#print axioms Kasumi.Impact.Partition.across_ae
#print axioms Kasumi.Impact.Partition.merge_space
#print axioms Kasumi.Impact.Partition.merge_time
