import ImpactFluxFloor

/-! The exact half-open heat interval for a positive material pressure floor. This includes nonnegative true pressure for a strictly positive pressure shift. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable (a : Fluid) {d : ℝ}


variable {u h q : ℝ} {b : Fluid}

def topHeat (a : Fluid) (u h : ℝ) :=
  scale a u * closed (alpha a.g.γ) (cutoff (pressureRatio a u h))

theorem top_mem (hu : 0 < u) (hh : 0 < h) :
    topHeat a u h ∈ Ioo (scale a u) (3*scale a u) := by
  have he := closed_strict (alpha_mem a.g.exponent)
  have hc := cutoff_mem (ratio_pos a hu hh)
  have hl := he (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hc) hc.1
  have hr := he (Ioo_subset_Icc_self hc) (right_mem_Icc.mpr zero_le_one) hc.2
  rw [closed_start] at hl
  rw [closed_end] at hr
  exact ⟨lt_mul_of_one_lt_right (scale_pos a hu) hl,
    (mul_lt_mul_of_pos_left hr (scale_pos a hu)).trans_eq (mul_comm _ _)⟩

theorem pressure_iff (hu : 0 < u) (hh : 0 < h) (hb : data a u (b,d)) :
    h ≤ b.P ↔ b.heat d ≤ topHeat a u h := by
  have hw := strength_mem (supersonic a hb)
  have hc := cutoff_mem (ratio_pos a hu hh)
  have he := (closed_strict (alpha_mem a.g.exponent)).le_iff_le
    (Ioo_subset_Icc_self hw) (Ioo_subset_Icc_self hc)
  rw [pressure_cut a hu hh hb,forward a hb,topHeat,← he]
  rw [closed,if_neg hw.1.ne']
  exact ⟨fun h => mul_le_mul_of_nonneg_left h (scale_pos a hu).le,
    fun h => le_of_mul_le_mul_left h (scale_pos a hu)⟩

theorem restricted (hu : 0 < u) (hh : 0 < h) :
    (∃! p : Fluid × ℝ, data a u p ∧ h ≤ p.1.P ∧ p.1.heat p.2 = q) ↔
      q ∈ Ioc (scale a u) (topHeat a u h) := by
  constructor
  · rintro ⟨⟨b,d⟩,⟨hb,hp,rfl⟩,_⟩
    exact ⟨(in_range a hb).1,(pressure_iff a hu hh hb).mp hp⟩
  intro hq
  obtain ⟨⟨b,d⟩,⟨hb,he⟩,hk⟩ := (inverse a hu).mpr
    (show q ∈ Ioo (scale a u) (3*scale a u) from ⟨hq.1,hq.2.trans_lt (top_mem a hu hh).2⟩)
  refine ⟨(b,d),⟨hb,(pressure_iff a hu hh hb).mpr (he.le.trans hq.2),he⟩,?_⟩
  exact fun p hp => hk p ⟨hp.1,hp.2.2⟩

theorem nonnegative (hu : 0 < u) (hh : 0 < a.g.pInf) :
    (∃! p : Fluid × ℝ, data a u p ∧ 0 ≤ p.1.p ∧ p.1.heat p.2 = q) ↔
      q ∈ Ioc (scale a u) (topHeat a u a.g.pInf) := by
  rw [← restricted a hu hh]
  apply existsUnique_congr
  intro p
  apply and_congr_right
  intro hp
  rw [Fluid.P,hp.1,le_add_iff_nonneg_left]

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.top_mem
#print axioms Kasumi.Impact.CubicFlux.pressure_iff
#print axioms Kasumi.Impact.CubicFlux.restricted
#print axioms Kasumi.Impact.CubicFlux.nonnegative
