import ImpactCoarseRectangle

/-! At the gas-liquid material contact the normal speed is continuous
and the transfer has zero heating. Pooling the two materials can still
give a strictly positive transverse term. This is separate from shear
variance within each material. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (B : Base) {t l r : ℝ}

theorem quiet_point (ht : t ≤ 0) (p : Vec) (hl : 0 < p 0) (hr : p 0 ≤ S.depth) :
    Solution.field d w b i (embed t p) = wet d S.liquid 0 b i := by
  rw [row_field,row,if_pos (ht.trans S.time_pos.le),if_pos ht]
  simp only [waiting,sheet,initialGas,Row.atPoint,Row.east,still_pos,
    show embed t p 1 = p 0 from rfl,if_neg (not_le.mpr hl),if_pos hr]

theorem resting_gas (ht : t ≤ 0) (ha : S.gas.s*t ≤ l) :
    let f := stateAt d w b i t
    ∀ᵐ p ∂box B l 0, f.ρ p = S.gas.a.ρ ∧ f.v 0 p = 0 ∧ f.v 1 p = 0 ∧
      f.v 2 p = S.f (p 0) := by
  intro f
  filter_upwards [ae_mono (box_sub B) (slab_ae l 0)] with p hp
  have he := gas_point d w b i ht p hp.2.1
  rw [if_neg (not_le.mpr (ha.trans_lt hp.1))] at he
  simp only [f,stateAt,snapshot,he]
  refine ⟨rfl,rfl,rfl,?_⟩
  change S.f (1 * (p 0 - 0 - 0 * (t-0))) = _
  simp only [sub_zero,zero_mul,one_mul]

theorem resting_water (ht : t ≤ 0) (hr : r ≤ S.depth) :
    Trace (stateAt d w b i t) (box B 0 r) S.liquid.ρ 0 d.α (liquidOffset d b i t) := by
  filter_upwards [ae_mono (box_sub B) (slab_ae 0 r)] with p hp
  simp only [stateAt,snapshot,quiet_point d w b i ht p hp.1 (hp.2.1.trans hr)]
  refine ⟨rfl,rfl,rfl,?_⟩
  change lateral d b i (embed t p) = _
  cases b <;> simp [lateral,y,embed,liquidOffset] <;> ring

theorem contact_moments (h : S.Oriented) (ht : t ∈ Set.Icc w.start 0)
    (ha : S.gas.s*t ≤ l) (hr : r ≤ S.depth) :
    Moments (stateAt d w b i t) (box B l r) := by
  have hp := actual_moments d w b i h ⟨ht.1,ht.2.trans (S.time_pos.trans w.late).le⟩
  have hl := w.initial.trans ((mul_le_mul_of_nonneg_left ht.1 S.gas.speed_pos.le).trans ha)
  exact moments_mono hp ((box_sub B).trans (slab_mono hl (hr.trans w.right_gt.le)))

theorem contact_formula (h : S.Oriented) (ht : t ∈ Set.Icc w.start 0)
    (ha : S.gas.s*t ≤ l) (hl : l < 0) (hr : 0 < r) (he : r ≤ S.depth) (hb : 0 < area B) :
    let f := stateAt d w b i t
    let L := S.gas.a.ρ * ((0-l)*area B)
    let R := S.liquid.ρ * (r*area B)
    let u := d.α * midpoint B + liquidOffset d b i t
    resolved f (box B l r) - thermalCell f (box B l r) =
      variance f (box B l 0) 2 + R * (d.α * height B)^2 / 24 +
      pooled L R (mean f (box B l 0) 2) u := by
  intro f L R u
  have hm : Moments f (box B l r) := contact_moments d w b i B h ht ha he
  have h₁ := resting_gas d w b i B ht.2 ha
  have h₂ := resting_water d w b i B ht.2 he
  have ma : massCell f (box B l 0) = L := by
    rw [constant_mass (h₁.mono fun _ a => a.1),box_volume B hl.le]
  rw [conservative_identity hm]
  rw [box_join B hl.le hr.le] at hm ⊢
  have hx : ∀ᵐ p ∂box B l 0 + box B 0 r, f.v 0 p = 0 :=
    ae_add_measure_iff.mpr ⟨h₁.mono (fun _ a => a.2.1),h₂.mono (fun _ a => a.2.1)⟩
  have hy : ∀ᵐ p ∂box B l 0 + box B 0 r, f.v 1 p = 0 :=
    ae_add_measure_iff.mpr ⟨h₁.mono (fun _ a => a.2.2.1),h₂.mono (fun _ a => a.2.2.1)⟩
  obtain ⟨mb,_,hu,_,hv⟩ := box_trace B hr hb S.liquid.density
    (moments_mono hm (Measure.le_add_left le_rfl)) h₂
  rw [sub_zero] at mb
  rw [collapse_axis hm hx hy,pair_variance hm 2,hv,hu,ma,mb]

theorem contact_extra (h : S.Oriented) (ht : t ∈ Set.Icc w.start 0)
    (ha : S.gas.s*t ≤ l) (hl : l < 0) (hr : 0 < r) (he : r ≤ S.depth) (hb : 0 < area B) :
    let f := stateAt d w b i t
    let R := S.liquid.ρ * (r*area B)
    let u := d.α * midpoint B + liquidOffset d b i t
    (∀ z, Transfer S.air (wet d S.liquid 0 b i) 0 0 0 z) ∧
    (variance f (box B l 0) 2 + R * (d.α * height B)^2 / 24 <
      resolved f (box B l r) - thermalCell f (box B l r) ↔ mean f (box B l 0) 2 ≠ u) := by
  intro f R u
  refine ⟨fun z => (air_joint d S b i z).1,?_⟩
  unfold f R u
  rw [contact_formula d w b i B h ht ha hl hr he hb,lt_add_iff_pos_right]
  exact pooled_positive (mul_pos S.gas.a.density (mul_pos (sub_pos.mpr hl) hb))
    (mul_pos S.liquid.density (mul_pos hr hb))

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.quiet_point
#print axioms Kasumi.Impact.Coarse.resting_gas
#print axioms Kasumi.Impact.Coarse.resting_water
#print axioms Kasumi.Impact.Coarse.contact_moments
#print axioms Kasumi.Impact.Coarse.contact_formula
#print axioms Kasumi.Impact.Coarse.contact_extra
