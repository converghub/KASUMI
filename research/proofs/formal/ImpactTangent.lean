import ImpactCritical

/-! One-sided tangent bounds with a positive quadratic remainder
in the exponent direction. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set Filter Topology

def convexRemainder (h t : ℝ) := h^2 * (t+h) / 256
def excess (h t g : ℝ) := speed g h t - convexRemainder h t * g^2
def excessRate (h t g : ℝ) := tilt g h t - convexRemainder h t * (2*g)

variable {a b c g h t : ℝ}

theorem excess_deriv (p : Regime h g) (ht : t ≤ h) :
    HasDerivAt (excess h t) (excessRate h t g) g := by
  apply ((tilt_formula p ht).sub (((hasDerivAt_id' g).pow 2).const_mul
    (convexRemainder h t))).congr_deriv
  unfold excessRate
  ring

theorem excess_chord (p : Three a b c h) (ht : t ∈ Icc (-h) h) :
    0 ≤ chord a b c (excess h t) := by
  have k := strong_curvature p ht
  unfold triple chord at k
  unfold chord excess convexRemainder
  linarith only [k]

theorem ordered_secants (p : Three a b c h) (ht : t ∈ Icc (-h) h) :
    slope (excess h t) a b ≤ slope (excess h t) a c ∧
      slope (excess h t) a c ≤ slope (excess h t) c b := by
  have k := excess_chord p ht
  unfold chord at k
  have h₀ := sub_pos.mpr p.left.order
  have h₁ := sub_pos.mpr p.right.order
  have h₂ := sub_pos.mpr (p.left.order.trans p.right.order)
  rw [slope_comm _ c b,slope_def_field,slope_def_field,slope_def_field,
    div_le_div_iff₀ h₀ h₂,div_le_div_iff₀ h₂ h₁]
  constructor <;> linarith only [k]

theorem excess_bounds (p : Range a c h) (ht : t ∈ Icc (-h) h) :
    excessRate h t a ≤ slope (excess h t) a c ∧
      slope (excess h t) a c ≤ excessRate h t c := by
  have q (b : ℝ) (hb : b ∈ Ioo a c) : Three a b c h :=
    ⟨⟨p.first,hb.1,p.width,(mul_lt_mul_of_pos_right hb.2 p.width).trans p.sound⟩,
      ⟨p.first.trans hb.1,hb.2,p.width,p.sound⟩⟩
  have pa : Regime h a :=
    ⟨p.width,p.first,(mul_lt_mul_of_pos_right p.order p.width).trans p.sound⟩
  have pc : Regime h c := ⟨p.width,p.first.trans p.order,p.sound⟩
  have l := (hasDerivAt_iff_tendsto_slope.mp (excess_deriv pa ht.2)).mono_left
    (nhdsGT_le_nhdsNE a)
  have r := (hasDerivAt_iff_tendsto_slope.mp (excess_deriv pc ht.2)).mono_left
    (nhdsLT_le_nhdsNE c)
  exact ⟨le_of_tendsto l ((eventually_mem_set.mpr (Ioo_mem_nhdsGT p.order)).mono fun b hb =>
    (ordered_secants (q b hb) ht).1),
    ge_of_tendsto r ((eventually_mem_set.mpr (Ioo_mem_nhdsLT p.order)).mono fun b hb =>
      (ordered_secants (q b hb) ht).2)⟩

theorem tangents (p : Range a c h) (ht : t ∈ Icc (-h) h) :
    tilt a h t * (c-a) + convexRemainder h t * (c-a)^2 ≤ gap a c h t ∧
    gap a c h t + convexRemainder h t * (c-a)^2 ≤ tilt c h t * (c-a) := by
  obtain ⟨hl,hr⟩ := excess_bounds p ht
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr p.order)] at hl
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr p.order)] at hr
  unfold excess excessRate at hl hr
  unfold gap
  constructor <;> linarith only [hl,hr]

theorem strict_tilt (p : Range a c h) (ht : t ∈ Ioc (-h) h) :
    tilt a h t < tilt c h t := by
  obtain ⟨hl,hr⟩ := tangents p (Ioc_subset_Icc_self ht)
  have hm : 0 < convexRemainder h t := by
    have hp := p.width
    have hb : 0 < t+h := by linarith only [ht.1]
    unfold convexRemainder
    positivity
  have hx := sub_pos.mpr p.order
  apply lt_of_mul_lt_mul_right _ hx.le
  linarith only [hl,hr,mul_pos hm (sq_pos_of_pos hx)]

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.excess_deriv
#print axioms Kasumi.Impact.Echo.excess_chord
#print axioms Kasumi.Impact.Echo.ordered_secants
#print axioms Kasumi.Impact.Echo.excess_bounds
#print axioms Kasumi.Impact.Echo.tangents
#print axioms Kasumi.Impact.Echo.strict_tilt
