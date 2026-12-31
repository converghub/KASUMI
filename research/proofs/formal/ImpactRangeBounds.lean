import ImpactRangeGrowth

/-! The same two constants apply to the entire family of gas inputs. The lower estimate allows any nonnegative pressure shift, the upper one uses a shift of at least one. -/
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


theorem comparison_below :
    ratioFloor G*growth p < material (standard p G) := by
  let e := Rail.fill p G one_pos
  let z := Rail.rise p
  let K := e.K z
  have hd : 0 < z := Rail.rise_pos p
  have hg := G.exponent
  have hK : 0 < K := e.K_pos hd.le
  have hc := boundK_pos G
  have he : K ≤ boundK G*(1+z) := K_le p G one_pos
  have hu := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul hc.le] at hu
  rw [doubled]
  refine lt_of_le_of_lt ?_
    (mul_lt_mul_of_pos_left (CubicFlux.sandwich e hd).1 two_pos)
  change ratioFloor G * (z^3/((1+z)*Real.sqrt (1+z))) ≤
    2*((G.γ+1)*z^3/(12*K*Real.sqrt (1*K)))
  rw [one_mul,ratioFloor]
  have hi := mul_le_mul he hu (Real.sqrt_nonneg _) (by positivity)
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ (G.γ+1)*z^3 by positivity)]

theorem comparison_above (hp : 1 ≤ G.pInf) :
    material (standard p G) < ratioCeiling G*growth p := by
  let e := Rail.fill p G one_pos
  let z := Rail.rise p
  let K := e.K z
  have hd : 0 < z := Rail.rise_pos p
  have hg := G.exponent
  have hK : 0 < K := e.K_pos hd.le
  have he : 1+z ≤ K := K_ge p G one_pos hp
  rw [doubled]
  refine lt_of_lt_of_le
    (mul_lt_mul_of_pos_left (CubicFlux.sandwich e hd).2 two_pos) ?_
  change 2*(3*((G.γ+1)*z^3/(12*K*Real.sqrt (1*K)))) ≤
    ratioCeiling G * (z^3/((1+z)*Real.sqrt (1+z)))
  rw [one_mul,ratioCeiling]
  have hi := mul_le_mul he (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _) hK.le
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ (G.γ+1)*z^3 by positivity)]

theorem wall_upper (hρ : 0 < ρ) (hν : 0 < ν) :
    wall (base p G hρ) ν ≤ (ρ+ρ*CubicFlux.saturation G.γ)*ν*height G^4 := by
  have ht := CubicFlux.compression_lt (Rail.fill p G hρ) (Rail.rise_pos p).le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.le hρ.le))
      hν.le) (pow_nonneg (height_pos G).le _)

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.comparison_below
#print axioms Kasumi.Impact.Atlas.Realization.comparison_above
#print axioms Kasumi.Impact.Atlas.Realization.wall_upper
