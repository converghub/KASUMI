import ImpactFluxDetermination

/-! Any fixed pressure floor, including nonnegative true pressure in a stiffened gas, cuts off the strong shock end. Express this cutoff without a cancellation-prone quadratic root. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable (a : Fluid) {d : ℝ}


variable {u h : ℝ} {b : Fluid}

def pressureRatio (a : Fluid) (u h : ℝ) :=
  h*(a.g.γ*(alpha a.g.γ)^2)/(a.ρ*u^2)

def cutoff (y : ℝ) := 2/(1+√(1+4*y))

theorem cutoff_mem (hx : 0 < x) : cutoff x ∈ Ioo (0:ℝ) 1 := by
  have he : 1 < √(1+4*x) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1+4*x by positivity),Real.sqrt_nonneg (1+4*x)]
  exact ⟨by unfold cutoff; positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem cutoff_eq (hx : 0 < x) : x*(cutoff x)^2 + cutoff x = 1 := by
  rw [cutoff]
  have h := Real.sq_sqrt (show 0 ≤ 1+4*x by positivity)
  have hp : 0 < 1+√(1+4*x) := by positivity
  field_simp
  nlinarith only [h]

theorem cutoff_iff (hx : 0 < x) (hy : 0 < y) :
    x*y^2+y ≤ 1 ↔ y ≤ cutoff x := by
  have hp := (cutoff_mem hx).1
  constructor
  · intro h
    by_contra! he
    linarith only [h,cutoff_eq hx,he,
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ he hp.le (show 2 ≠ 0 by decide)) hx]
  intro he
  linarith only [cutoff_eq hx,he,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le he 2) hx.le]

theorem ratio_pos (hu : 0 < u) (hh : 0 < h) : 0 < pressureRatio a u h :=
  div_pos (mul_pos hh (mul_pos (zero_lt_one.trans a.g.exponent)
    (sq_pos_of_pos (alpha_mem a.g.exponent).1))) (mul_pos a.density (sq_pos_of_pos hu))

theorem pressure_cut (hu : 0 < u) (hh : 0 < h) (hb : data a u (b,d)) :
    h ≤ b.P ↔ strength (mach (b,d)) ≤ cutoff (pressureRatio a u h) := by
  have hv := (strength_mem (supersonic a hb)).1
  have ha := (alpha_mem a.g.exponent).1
  have hp := a.density
  have hg := zero_lt_one.trans a.g.exponent
  generalize hm : mach (b,d) = N at hv ⊢
  rw [← cutoff_iff (ratio_pos a hu hh) hv,upstream a hb hm,pressure_rise a hb hm,pressureRatio]
  field_simp
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> intro hm <;> linarith only [hm]

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.cutoff_mem
#print axioms Kasumi.Impact.CubicFlux.cutoff_eq
#print axioms Kasumi.Impact.CubicFlux.cutoff_iff
#print axioms Kasumi.Impact.CubicFlux.ratio_pos
#print axioms Kasumi.Impact.CubicFlux.pressure_cut
