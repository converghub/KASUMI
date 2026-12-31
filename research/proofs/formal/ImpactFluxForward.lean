import ImpactFluxOrder

/-! Data at a fixed relative normal Mach. The fraction of the lost normal speed determines compression. The velocity and density set the dimensional scale. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable (a : Fluid) {d : ℝ}


variable {u N : ℝ} {b : Fluid}

theorem strength_strict : StrictMonoOn strength (Ioi 1) := by
  intro x hx y _ he
  have hp : 0 < x := zero_lt_one.trans hx
  rw [strength,strength]
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (sq_pos_of_pos hp)
    (pow_lt_pow_left₀ he hp.le (by decide))) _

theorem alpha_product (hg : 1 < g) : (g+1)*alpha g = 2 :=
  mul_div_cancel₀ _ (by linarith)

theorem compressed (hg : 1 < g) (hw : w ∈ Ioo (0:ℝ) 1) :
    ratio (alpha g) w ∈ Ioo 1 (saturation g) := by
  have ha := alpha_mem hg
  have hz := denom_pos (Ioo_subset_Icc_self ha) (Ioo_subset_Ico_self hw)
  rw [ratio,mem_Ioo,← one_div,saturation]
  constructor
  · exact (one_lt_div hz).mpr (sub_lt_self _ (mul_pos ha.1 hw.1))
  rw [div_lt_div_iff₀ hz (sub_pos.mpr hg)]
  linarith only [hw.2,congrArg (· * w) (alpha_product hg)]

def mach (p : Fluid × ℝ) := p.1.s p.2/p.1.c

theorem supersonic (h : data a u (b,d)) : 1 < mach (b,d) :=
  (one_lt_div b.c_pos).mpr (b.shock h.2.2.1)

theorem known_ratio (h : data a u (b,d)) :
    b.r d = ratio (alpha a.g.γ) (strength (mach (b,d))) := by
  have hg : b.g = a.g := h.1
  rw [← hg]
  exact (ratio_jump b h.2.2.1).symm

theorem forward (h : data a u (b,d)) :
    b.heat d = scale a u * value (alpha a.g.γ) (strength (mach (b,d))) := by
  have hd : 0 < d := h.2.2.1
  have hg : b.g = a.g := h.1
  have hp : b.ρ = a.ρ := h.2.1
  have hu : b.v d = u := h.2.2.2
  rw [exact _ hd,velocity_cube _ hd.le,hu,hg,hp,known_ratio a h,
    value_eq (alpha_mem a.g.exponent) (strength_mem (supersonic a h)),material]
  rfl

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.strength_strict
#print axioms Kasumi.Impact.CubicFlux.alpha_product
#print axioms Kasumi.Impact.CubicFlux.compressed
#print axioms Kasumi.Impact.CubicFlux.supersonic
#print axioms Kasumi.Impact.CubicFlux.known_ratio
#print axioms Kasumi.Impact.CubicFlux.forward
