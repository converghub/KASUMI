import ImpactFluxRisk

/-! A bounded shock coordinate w and a material coordinate α. Only one real power remains. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable {α w u v : ℝ} {n : ℕ}


def alpha (g : ℝ) := 2/(g+1)
def strength (N : ℝ) := 1-1/N^2
def ratio (α w : ℝ) := (1-α*w)⁻¹
def kernel (α w : ℝ) := (1-α*w)^((2:ℝ)-2/α)
def foundation (α : ℝ) := (1-α)*(2-α)/3
def start (α w : ℝ) := 1 + 2*(1-α)*w + 3*foundation α*w^2

def value (α w : ℝ) := 3-(1-w)*((kernel α w - start α w)/(foundation α*w^3))

theorem alpha_mem (hg : 1 < g) : alpha g ∈ Ioo (0:ℝ) 1 := by
  have hp : 0 < g+1 := by linarith
  exact ⟨div_pos two_pos hp,(div_lt_one hp).mpr (by linarith)⟩

theorem strength_mem (h : 1 < x) : strength x ∈ Ioo (0:ℝ) 1 := by
  have hp : 1 < x^2 := by nlinarith
  have hq := zero_lt_one.trans hp
  exact ⟨sub_pos.mpr ((div_lt_one hq).mpr hp),sub_lt_self _ (one_div_pos.mpr hq)⟩

theorem foundation_pos (ha : α ∈ Ioo (0:ℝ) 1) : 0 < foundation α :=
  div_pos (mul_pos (sub_pos.mpr ha.2) (by linarith [ha.2])) (by norm_num)

theorem denom_pos (ha : α ∈ Icc (0:ℝ) 1) (hw : w ∈ Ico (0:ℝ) 1) :
    0 < 1-α*w := sub_pos.mpr ((mul_le_of_le_one_left hw.1 ha.2).trans_lt hw.2)

theorem kernel_pos (ha : α ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ico (0:ℝ) 1) :
    0 < kernel α w := rpow_pos_of_pos (denom_pos (Ioo_subset_Icc_self ha) hw) _

theorem ratio_jump (a : Fluid) {d : ℝ} (hd : 0 < d) :
    ratio (alpha a.g.γ) (strength (a.s d/a.c)) = a.r d := by
  have hk := a.K_pos hd.le
  have ha := a.A_pos
  have hb := a.B_pos
  have h : strength (a.s d/a.c) = a.B*d/a.K d := by
    rw [strength,a.relative hd.le, add_div' _ _ _ ha.ne',one_mul,← Fluid.K,
      one_div,inv_div,sub_div' hk.ne']
    simp [Fluid.K]
  have h' : alpha a.g.γ = 1/a.B := by rw [alpha,Fluid.B,one_div,inv_div]
  rw [ratio,h,h',← mul_div_assoc,← mul_assoc,one_div,inv_mul_cancel₀ hb.ne',one_mul,
    sub_div' hk.ne',one_mul,inv_div,Fluid.r]

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.alpha_mem
#print axioms Kasumi.Impact.CubicFlux.strength_mem
#print axioms Kasumi.Impact.CubicFlux.foundation_pos
#print axioms Kasumi.Impact.CubicFlux.denom_pos
#print axioms Kasumi.Impact.CubicFlux.kernel_pos
#print axioms Kasumi.Impact.CubicFlux.ratio_jump
