import ImpactCoarseCut

/-! A physical three-dimensional slab and the chart used in the
space-time ledger agree as measures on integrable sections. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge MeasureTheory

abbrev slab (l r : ℝ) := (volume : Measure Vec).restrict (footprint l r)
abbrev Plane (x : ℝ) := {p : Vec | p 0 ≤ x}
def embed (t : ℝ) (p : Vec) : X := ![t,p 0,p 1,p 2]
def stretch (l r : ℝ) (p : Vec) : Vec := ![l + (r-l) * p 0,p 1,p 2]

variable {l x r : ℝ}

theorem measurable_plane (a : ℝ) : MeasurableSet (Plane a) :=
  measurableSet_le (measurable_pi_apply _) measurable_const

theorem slab_volume (hl : l ≤ r) : (slab l r).real Set.univ = r-l := by
  simp [slab,footprint,Measure.real,Real.volume_Icc_pi,Fin.prod_univ_three,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hl)]

theorem slab_ae (l r : ℝ) :
    ∀ᵐ p ∂slab l r, l < p 0 ∧ p 0 ≤ r ∧ p 1 ∈ Set.Icc (0:ℝ) 1 ∧ p 2 ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [Apex.ae_footprint l r,ae_restrict_mem (show MeasurableSet (footprint l r)
    from measurableSet_Icc)] with p hl hp
  exact ⟨hl,((footprint_iff _).mp hp).1.2,((footprint_iff _).mp hp).2⟩

theorem slab_mono {a b : ℝ} (ha : a ≤ l) (hb : r ≤ b) : slab l r ≤ slab a b := by
  apply Measure.restrict_mono _ le_rfl
  intro p hp
  obtain ⟨hz,h⟩ := (footprint_iff _).mp hp
  exact (footprint_iff _).mpr ⟨⟨ha.trans hz.1,hz.2.trans hb⟩,h⟩

theorem slab_left (hr : x ≤ r) : (slab l r).restrict (Plane x) = slab l x := by
  rw [slab,Measure.restrict_restrict (measurable_plane x)]
  congr 1
  ext p
  rw [Set.mem_inter_iff,footprint_iff,footprint_iff]
  exact ⟨fun h => ⟨⟨h.2.1.1,h.1⟩,h.2.2⟩,
    fun h => ⟨h.1.2,⟨h.1.1,h.1.2.trans hr⟩,h.2⟩⟩

theorem slab_right (hl : l ≤ x) : (slab l r).restrict (Plane x)ᶜ = slab x r := by
  rw [slab,Measure.restrict_restrict (measurable_plane x).compl]
  apply Measure.restrict_congr_set
  have hn : ∀ᵐ p : Vec ∂volume, p 0 ≠ x :=
    Measure.ae_eval_ne (fun _ : Axis => (volume : Measure ℝ)) 0 x
  filter_upwards [hn] with p hp
  apply propext
  change p ∈ (Plane x)ᶜ ∩ footprint l r ↔ p ∈ footprint x r
  rw [Set.mem_inter_iff,footprint_iff,footprint_iff]
  constructor
  · rintro ⟨ha,hb,h⟩
    change ¬p 0 ≤ x at ha
    exact ⟨⟨(lt_of_not_ge ha).le,hb.2⟩,h⟩
  rintro ⟨ha,h⟩
  exact ⟨not_le.mpr (ha.1.lt_of_ne hp.symm),⟨hl.trans ha.1,ha.2⟩,h⟩

theorem slab_join (hl : l ≤ x) (hr : x ≤ r) : slab l r = slab l x + slab x r := by
  rw [←slab_left hr,←slab_right hl,Measure.restrict_add_restrict_compl (measurable_plane x)]

theorem slab_cut_volumes (hl : l ≤ x) (hr : x ≤ r) :
    (slab l r).real (Plane x) = x-l ∧ (slab l r).real (Plane x)ᶜ = r-x := by
  have a := congrArg (fun μ : Measure Vec => μ.real Set.univ) (slab_left (l := l) hr)
  have b := congrArg (fun μ : Measure Vec => μ.real Set.univ) (slab_right (r := r) hl)
  have j := a.trans (slab_volume hl)
  have k := b.trans (slab_volume hr)
  simp only [measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter] at j k
  exact ⟨j,k⟩

theorem embed_cont (t : ℝ) : Continuous (embed t) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 2

theorem embed_region {a b t : ℝ} {L R : Line} {p : Vec}
    (ht : t ∈ Set.Icc a b) (hp : p ∈ footprint (pos L t) (pos R t)) :
    embed t p ∈ region a b L R := ⟨ht,(footprint_iff _).mp hp⟩

theorem stretch_cont (l r : ℝ) : Continuous (stretch l r) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const.add (continuous_const.mul (continuous_apply 0))
  · exact continuous_apply 1
  · exact continuous_apply 2

theorem stretch_maps (hl : l ≤ r) : Set.MapsTo (stretch l r) (footprint 0 1) (footprint l r) := by
  intro p hp
  obtain ⟨hx,h⟩ := (footprint_iff _).mp hp
  refine (footprint_iff _).mpr ⟨⟨le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hl) hx.1),?_⟩,h⟩
  change l + (r-l)*p 0 ≤ r
  linarith only [mul_le_of_le_one_right (sub_nonneg.mpr hl) hx.2]

theorem slab_fibres {g : Vec → ℝ} (hg : Integrable g (slab l r)) :
    (∫ p, g p ∂slab l r) =
      ∫ y in Set.Icc (0 : Fin 2 → ℝ) 1, ∫ z in Set.Icc l r, g ![z,y 0,y 1] := by
  let E : ℝ × (Fin 2 → ℝ) ≃ᵐ Vec :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have he : MeasurePreserving E :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _
  have ep (z : ℝ) (y : Fin 2 → ℝ) : E (z,y) = ![z,y 0,y 1] := by
    funext k
    fin_cases k <;> rfl
  have hs : E ⁻¹' footprint l r = Set.Icc l r ×ˢ Set.Icc (0 : Fin 2 → ℝ) 1 := by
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
  have hi := (he.integrableOn_comp_preimage E.measurableEmbedding
    (s := footprint l r) (f := g)).mpr hg
  rw [hs,IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict] at hi
  rw [slab,←he.setIntegral_preimage_emb E.measurableEmbedding,hs,Measure.volume_eq_prod,
    ←Measure.prod_restrict,integral_prod_symm (fun x => g (E x)) hi]
  simp only [ep]

theorem slab_change {g : Vec → ℝ} (hl : l ≤ r) (hg : ContinuousOn g (footprint l r)) :
    (∫ p, g p ∂slab l r) =
      ∫ p in Set.Icc (0 : Vec) 1, (r-l) * g (stretch l r p) := by
  have he : footprint 0 1 = Set.Icc (0 : Vec) 1 := by
    rw [footprint,show ![0,0,0] = (0 : Vec) by funext i; fin_cases i <;> rfl,
      show ![1,1,1] = (1 : Vec) by funext i; fin_cases i <;> rfl]
  have hi : ContinuousOn (fun p => (r-l) * g (stretch l r p)) (footprint 0 1) :=
    continuousOn_const.mul (hg.comp (stretch_cont _ _).continuousOn (stretch_maps hl))
  rw [←he,slab_fibres hg.integrableOn_Icc,slab_fibres hi.integrableOn_Icc]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  exact fibre_integral (fun z => g ![z,y 0,y 1]) hl

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.measurable_plane
#print axioms Kasumi.Impact.Coarse.slab_volume
#print axioms Kasumi.Impact.Coarse.slab_ae
#print axioms Kasumi.Impact.Coarse.slab_mono
#print axioms Kasumi.Impact.Coarse.slab_left
#print axioms Kasumi.Impact.Coarse.slab_right
#print axioms Kasumi.Impact.Coarse.slab_join
#print axioms Kasumi.Impact.Coarse.slab_cut_volumes
#print axioms Kasumi.Impact.Coarse.embed_cont
#print axioms Kasumi.Impact.Coarse.embed_region
#print axioms Kasumi.Impact.Coarse.stretch_cont
#print axioms Kasumi.Impact.Coarse.stretch_maps
#print axioms Kasumi.Impact.Coarse.slab_fibres
#print axioms Kasumi.Impact.Coarse.slab_change
