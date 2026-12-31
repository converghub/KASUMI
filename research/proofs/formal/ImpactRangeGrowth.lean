import ImpactRangeUniform
import ImpactFluxLaw

/-! Uniform shock growth across all gas exponents and incident strengths. The normalization interpolates between the cubic and three-halves powers of the pressure jump. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Realization
open Coupled MeasureTheory Set Filter
open scoped Topology

open Cylinder
open Crossing (Profile Params)
open Rail (Rig Drive)
open Rim (Arc)

variable {f g : Profile} {S : Set ℝ} {μ : Measure ℝ} {h : ℝ}

variable {r q : Rig} {c : Arc} {T a b M N ω ρ : ℝ} {v : Vec} {x : Channels}

variable {B J Q A : ℝ} {d : Drive}

variable {ν k ξ L D : ℝ}

variable (p : Params) (G : StiffPhase.EOS)


def growth (p : Params) :=
  let d := Rail.rise p
  d^3 / ((1+d)*Real.sqrt (1+d))

def boundK (G : StiffPhase.EOS) := G.γ*(1+G.pInf)
def ratioFloor (G : StiffPhase.EOS) := (G.γ+1)/(6*boundK G*Real.sqrt (boundK G))
def ratioCeiling (G : StiffPhase.EOS) := (G.γ+1)/2

theorem gas_le : (Crossing.up p).p ≤ 1 :=
  (div_le_one (zero_lt_one.trans p.exponent)).mpr p.exponent.le

theorem growth_pos : 0 < growth p := by
  have hd := Rail.rise_pos p
  unfold growth
  positivity

theorem boundK_pos : 0 < boundK G :=
  mul_pos (zero_lt_one.trans G.exponent) (add_pos_of_pos_of_nonneg one_pos G.stiff)

theorem ratioFloor_pos : 0 < ratioFloor G := by
  have hg := G.exponent
  have hp := boundK_pos G
  unfold ratioFloor
  positivity

theorem ratioCeiling_pos : 0 < ratioCeiling G := by
  have hg := G.exponent
  unfold ratioCeiling
  positivity

theorem K_le (hρ : 0 < ρ) :
    (Rail.fill p G hρ).K (Rail.rise p) ≤ boundK G*(1+Rail.rise p) := by
  change G.γ*((Crossing.up p).p+G.pInf)+(G.γ+1)/2*Rail.rise p ≤ _
  have hg := zero_lt_one.trans G.exponent
  have he : (G.γ+1)/2 ≤ boundK G := by
    unfold boundK
    linarith [G.exponent,mul_nonneg hg.le G.stiff]
  rw [mul_add (boundK G),mul_one]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (gas_le p) le_rfl) hg.le)
    (mul_le_mul_of_nonneg_right he (Rail.rise_pos p).le)

theorem K_ge (hρ : 0 < ρ) (hp : 1 ≤ G.pInf) :
    1+Rail.rise p ≤ (Rail.fill p G hρ).K (Rail.rise p) := by
  rw [Fluid.K]
  refine add_le_add ?_ (le_mul_of_one_le_left (Rail.rise_pos p).le
    (Rail.fill p G hρ).B_gt.le)
  exact one_le_mul_of_one_le_of_one_le G.exponent.le
    (hp.trans (le_add_of_nonneg_left (Crossing.up p).pressure.le))

theorem doubled : material (standard p G) =
    2*(Rail.fill p G one_pos).heat (Rail.rise p) := by
  rw [material,←((standard p G).fits false).heat,←((standard p G).fits true).heat,two_mul]
  rfl

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.gas_le
#print axioms Kasumi.Impact.Atlas.Realization.growth_pos
#print axioms Kasumi.Impact.Atlas.Realization.boundK_pos
#print axioms Kasumi.Impact.Atlas.Realization.ratioFloor_pos
#print axioms Kasumi.Impact.Atlas.Realization.ratioCeiling_pos
#print axioms Kasumi.Impact.Atlas.Realization.K_le
#print axioms Kasumi.Impact.Atlas.Realization.K_ge
#print axioms Kasumi.Impact.Atlas.Realization.doubled
