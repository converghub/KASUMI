import ImpactFluxEndpoint

/-! The entire compression interval is attained by strictly positive finite pressure rises in one unchanged fluid. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable (a : Fluid) {d : ℝ}


theorem compression_lt (hd : 0 ≤ d) : a.r d < saturation a.g.γ := by
  rw [Fluid.r,saturation,div_lt_div_iff₀ (sub_pos.mpr (a.K_gt hd)) (sub_pos.mpr a.g.exponent)]
  rw [Fluid.K,Fluid.B]
  linarith only [a.A_pos]

def rise (a : Fluid) (r : ℝ) := 2*a.A*(r-1) / ((a.g.γ+1)-(a.g.γ-1)*r)

theorem rise_pos (hr : r ∈ Ioo 1 (saturation a.g.γ)) : 0 < rise a r := by
  have he := (lt_div_iff₀ (sub_pos.mpr a.g.exponent)).mp hr.2
  exact div_pos (mul_pos (mul_pos two_pos a.A_pos) (sub_pos.mpr hr.1))
    (sub_pos.mpr (by rwa [mul_comm]))

theorem rise_iff (hd : 0 ≤ d) (hr : r ∈ Ioo 1 (saturation a.g.γ)) :
    a.r d = r ↔ rise a r = d := by
  have he := (lt_div_iff₀ (sub_pos.mpr a.g.exponent)).mp hr.2
  rw [Fluid.r,div_eq_iff (sub_pos.mpr (a.K_gt hd)).ne',rise,
    div_eq_iff (sub_pos.mpr (show (a.g.γ-1)*r < a.g.γ+1 by rwa [mul_comm])).ne',
    Fluid.K,Fluid.B]
  constructor <;> intro h <;> linarith only [h]

theorem compression_increases : StrictMonoOn a.r (Ici 0) := by
  intro d hd e he h
  rw [Fluid.r,Fluid.r,div_lt_div_iff₀ (sub_pos.mpr (a.K_gt hd)) (sub_pos.mpr (a.K_gt he)),
    Fluid.K,Fluid.K]
  linarith only [mul_lt_mul_of_pos_left h a.A_pos]

theorem compression : BijOn a.r (Ioi 0) (Ioo 1 (saturation a.g.γ)) := by
  refine ⟨fun _ hd => ⟨a.r_gt hd,compression_lt a (le_of_lt hd)⟩,
    (compression_increases a).injOn.mono Ioi_subset_Ici_self,?_⟩
  intro r hr
  have hd := rise_pos a hr
  exact ⟨rise a r,hd,(rise_iff a hd.le hr).mpr rfl⟩

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.compression_lt
#print axioms Kasumi.Impact.CubicFlux.rise_pos
#print axioms Kasumi.Impact.CubicFlux.rise_iff
#print axioms Kasumi.Impact.CubicFlux.compression_increases
#print axioms Kasumi.Impact.CubicFlux.compression
