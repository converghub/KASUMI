import ImpactFluxAttain

/-! A complete identification theorem from a velocity drop and a calorimetric flux. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable (a : Fluid) {d : ℝ}


variable {u q : ℝ} {b c : Fluid} {e : ℝ}

theorem normalized_data (h : data a u (b,d)) :
    normalized a.g.γ (b.r d) = b.heat d / scale a u := by
  change b.g = a.g ∧ b.ρ = a.ρ ∧ 0 < d ∧ b.v d = u at h
  rw [← h.1,← correction_eq b h.2.2.1,correction,velocity_cube _ h.2.2.1.le,
    h.2.2.2,h.1,h.2.1,scale]

theorem injective (hb : data a u (b,d)) (hc : data a u (c,e))
    (hq : b.heat d = c.heat e) : (b,d) = (c,e) := by
  have h₁ := normalized_data a hb
  have h₂ := normalized_data a hc
  change b.g = a.g ∧ b.ρ = a.ρ ∧ 0 < d ∧ b.v d = u at hb
  change c.g = a.g ∧ c.ρ = a.ρ ∧ 0 < e ∧ c.v e = u at hc
  obtain ⟨hgb,hpb,hd,hvb⟩ := hb
  obtain ⟨hgc,hpc,he,hvc⟩ := hc
  have hr : b.r d = c.r e := by
    apply (bijection a.g.exponent).injOn
    · rw [← hgb]; exact (compression b).mapsTo hd
    · rw [← hgc]; exact (compression c).mapsTo he
    rw [h₁,h₂,hq]
  have hδ : d = e := by
    exact (jump_recover b hd).symm.trans (by
      rw [hpb,hvb,hr,← hpc,← hvc,jump_recover c he])
  have hg := hgb.trans hgc.symm
  have hp := hpb.trans hpc.symm
  have hP := recover_pressure b hd
  rw [hg,hr,hδ,recover_pressure c he,Fluid.P,Fluid.P,hg] at hP
  have ht : c.p = b.p := add_right_cancel hP
  cases b
  cases c
  simp only at hg hp ht
  subst_vars
  rfl

theorem inverse (hu : 0 < u) :
    (∃! p : Fluid × ℝ, data a u p ∧ p.1.heat p.2 = q) ↔
      q ∈ Ioo (scale a u) (3*scale a u) := by
  constructor
  · rintro ⟨⟨b,d⟩,⟨hb,rfl⟩,_⟩
    exact in_range a hb
  intro hq
  obtain ⟨⟨b,d⟩,hb,h⟩ := attain a hu hq
  refine ⟨(b,d),⟨hb,h⟩,?_⟩
  rintro ⟨c,e⟩ ⟨hc,h'⟩
  exact injective a hc hb (h'.trans h.symm)

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.normalized_data
#print axioms Kasumi.Impact.CubicFlux.injective
#print axioms Kasumi.Impact.CubicFlux.inverse
