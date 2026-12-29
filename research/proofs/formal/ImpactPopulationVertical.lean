import ImpactPopulationSite

/-! A reference-free upper extension. At each volume take the least energy of a covered state with at least the requested entropy. Empty fibres are assigned zero and never occur at a selected front. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {F G : Plane → ℝ} {S : Set Plane} {x z : Plane}

def above (S : Set Plane) (x z : Plane) :=
  z ∈ positive ∧ z ∈ closure S ∧ x 0 = z 0 ∧ x 1 ≤ z 1

def ladder (S : Set Plane) (F : Plane → ℝ) (x : Plane) :=
  F '' {z | above S x z}

def ceiling (S : Set Plane) (F : Plane → ℝ) (x : Plane) := sInf (ladder S F x)

theorem vertical (hf : Envelope.Stable F) (hx : above S x z) : F x ≤ F z := by
  have hp : x ∈ positive := show 0 < x 0 by rw [hx.2.2.1]; exact hx.1
  rcases eq_or_ne x z with he|hne
  · rw [he]
  have h := strict_support positive_convex hf hp hx.1 hne
  have hg : 0 < tval F x := (hf x hp).gradient.2
  rw [tangent_plane,hx.2.2.1,sub_self,mul_zero,sub_zero] at h
  exact (le_add_of_nonneg_right (mul_nonneg hg.le (sub_nonneg.mpr hx.2.2.2))).trans h.le

theorem vertical_floor (hf : Envelope.Stable F) (x : Plane) :
    F x ∈ lowerBounds (ladder S F x) := by
  rintro _ ⟨z,hz,rfl⟩
  exact vertical hf hz

theorem interval (hf : Envelope.Stable F) (hx : above S x z) :
    F x ≤ ceiling S F x ∧ ceiling S F x ≤ F z := by
  have hm : F z ∈ ladder S F x := ⟨z,hx,rfl⟩
  exact ⟨le_csInf ⟨_,hm⟩ (vertical_floor hf x),csInf_le ⟨_,vertical_floor hf x⟩ hm⟩

theorem ceiling_eq (hf : Envelope.Stable F) (hp : x ∈ positive) (hx : x ∈ closure S) :
    ceiling S F x = F x :=
  (interval hf (show above S x x from ⟨hp,hx,rfl,le_rfl⟩)).2.antisymm
    (interval hf (show above S x x from ⟨hp,hx,rfl,le_rfl⟩)).1

theorem ceiling_data (he : EqOn F G (positive ∩ closure S)) : ceiling S F = ceiling S G := by
  ext x
  exact congrArg sInf (image_congr fun _ hz => he ⟨hz.1,hz.2.1⟩)

theorem projection {U : Set Plane} (hu : IsOpen U) (S : Set Plane) :
    MeasurableSet {x | ∃ z, above S x z ∧ z ∈ U} := by
  let B : Set (Plane × Plane) := {p | p.2 ∈ closure S ∧ p.1 0 = p.2 0 ∧ p.1 1 ≤ p.2 1}
  have hc : IsClosed B := (isClosed_closure.preimage continuous_snd).inter <|
    (isClosed_eq (show Continuous (fun p : Plane × Plane => p.1 0) by fun_prop)
      (show Continuous (fun p : Plane × Plane => p.2 0) by fun_prop)).inter
    (isClosed_le (show Continuous (fun p : Plane × Plane => p.1 1) by fun_prop)
      (show Continuous (fun p : Plane × Plane => p.2 1) by fun_prop))
  let V : Set (Plane × Plane) := Prod.snd ⁻¹' (positive ∩ U)
  have hV : IsOpen V := (positive_open.inter hu).preimage continuous_snd
  have hl : IsLocallyClosed (V ∩ B) := ⟨V,B,hV,hc,rfl⟩
  haveI := hl.locallyCompactSpace
  have hσ : IsSigmaCompact (V ∩ B) := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have he : {x | ∃ z, above S x z ∧ z ∈ U} = Prod.fst '' (V ∩ B) := by
    ext x
    constructor
    · rintro ⟨z,⟨hp,hz⟩,hu⟩
      exact ⟨(x,z),⟨⟨hp,hu⟩,hz⟩,rfl⟩
    rintro ⟨⟨p,z⟩,⟨⟨hp,hu⟩,hz⟩,rfl⟩
    exact ⟨z,⟨hp,hz⟩,hu⟩
  obtain ⟨K,hk,he'⟩ := hσ.image continuous_fst
  rw [he,←he']
  exact MeasurableSet.iUnion fun i => (hk i).measurableSet

theorem continuous_law (hf : Envelope.Stable F) : ContinuousOn F positive :=
  fun x hx => (hf x hx).smooth.continuousAt.continuousWithinAt

theorem ceiling_measurable (hf : Envelope.Stable F) (S : Set Plane) : Measurable (ceiling S F) := by
  have hn : MeasurableSet {x | (ladder S F x).Nonempty} := by
    simp only [ladder,image_nonempty]
    simpa only [mem_univ,and_true,Set.Nonempty,mem_setOf_eq] using
      projection isOpen_univ S
  apply measurable_of_Iio
  intro a
  let U := positive ∩ F ⁻¹' Iio a
  have hm := projection ((continuous_law hf).isOpen_inter_preimage positive_open
    (show IsOpen (Iio a) from isOpen_Iio)) S
  have he : ceiling S F ⁻¹' Iio a = {x | ∃ z, above S x z ∧ z ∈ U} ∪
      ({x | (ladder S F x).Nonempty}ᶜ ∩ {x | (0:ℝ) < a}) := by
    ext x
    change sInf (ladder S F x) < a ↔ (∃ z, above S x z ∧ z ∈ U) ∨
      (¬ (ladder S F x).Nonempty) ∧ 0 < a
    by_cases hb : (ladder S F x).Nonempty
    · rw [csInf_lt_iff ⟨_,vertical_floor hf x⟩ hb]
      constructor
      · rintro ⟨_,⟨z,hz,rfl⟩,hz'⟩
        exact .inl ⟨z,hz,hz.1,hz'⟩
      rintro (⟨z,hz,_,hz'⟩|⟨hn,_⟩)
      · exact ⟨_,⟨z,hz,rfl⟩,hz'⟩
      exact (hn hb).elim
    rw [Set.not_nonempty_iff_eq_empty.mp hb,Real.sInf_empty]
    constructor
    · exact fun h => .inr ⟨not_nonempty_empty,h⟩
    rintro (⟨z,hz,_⟩|⟨_,h⟩)
    · exact (hb ⟨_,z,hz,rfl⟩).elim
    exact h
  rw [he]
  have ho : MeasurableSet {x : Plane | (0:ℝ) < a} := by
    by_cases hh : 0 < a <;> simp [hh]
  exact hm.union (hn.compl.inter ho)

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.vertical
#print axioms Kasumi.Impact.Atlas.Calorimetry.vertical_floor
#print axioms Kasumi.Impact.Atlas.Calorimetry.interval
#print axioms Kasumi.Impact.Atlas.Calorimetry.ceiling_eq
#print axioms Kasumi.Impact.Atlas.Calorimetry.ceiling_data
#print axioms Kasumi.Impact.Atlas.Calorimetry.projection
#print axioms Kasumi.Impact.Atlas.Calorimetry.continuous_law
#print axioms Kasumi.Impact.Atlas.Calorimetry.ceiling_measurable
