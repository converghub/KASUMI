import ImpactFluxMach

/-! Reduction to the Mach coordinate w=1−1/N² and the material coordinate α=2/(γ+1). -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable {α w u v : ℝ} {n : ℕ}


theorem power_map (ha : α ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1) :
    (ratio α w)^(2/α-1) = kernel α w / (1-α*w) := by
  have hz := denom_pos (Ioo_subset_Icc_self ha) (Ioo_subset_Ico_self hw)
  rw [ratio,inv_rpow hz.le,← rpow_neg hz.le,kernel,← rpow_sub_one hz.ne']
  congr 1
  ring

theorem value_eq (ha : α ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1) :
    value α w = normalized (2/α-1) (ratio α w) := by
  have hz := denom_pos (Ioo_subset_Icc_self ha) (Ioo_subset_Ico_self hw)
  have hp : 0 < 1-α := sub_pos.mpr ha.2
  have hq : 0 < 2-α := by linarith [ha.2]
  have ht := ha.1
  have hs := hw.1
  have hm : ratio α w-1 = α*w/(1-α*w) := by rw [ratio]; field_simp
  rw [value,normalized,F,power_map ha hw,cubic,hm,ratio,start,foundation,sub_add_cancel,
    show 2/α-1-1 = 2*(1-α)/α by field_simp; ring,show 2/α-1 = (2-α)/α by field_simp]
  field_simp
  ring

theorem material (g : ℝ) : 2/alpha g-1 = g := by
  rw [alpha,div_div_eq_mul_div]
  ring

theorem physical (a : Fluid) {d : ℝ} (hd : 0 < d) :
    value (alpha a.g.γ) (strength (a.s d/a.c)) = correction a d := by
  have hN := (one_lt_div a.c_pos).mpr (a.shock hd)
  rw [value_eq (alpha_mem a.g.exponent) (strength_mem hN),material a.g.γ,
    ratio_jump a hd,correction_eq a hd]

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.power_map
#print axioms Kasumi.Impact.CubicFlux.value_eq
#print axioms Kasumi.Impact.CubicFlux.material
#print axioms Kasumi.Impact.CubicFlux.physical
