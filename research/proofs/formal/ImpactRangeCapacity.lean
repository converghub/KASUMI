import ImpactRangeDensity

/-! Increasing the common pressure offset suffices for an arbitrary finite viscosity demand. The reference exponent, heat capacity, energy offset and pressure jump stay prescribed. -/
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

variable (p : Params) (G : StiffPhase.EOS) {d : Drive} {ξ : ℝ}


def ceiling (p : Params) (G : StiffPhase.EOS) (a b : ℝ) :=
  let r := standard p G
  capacity (blockMass r a b) (stretch r) (modulus r)

def height (G : StiffPhase.EOS) := (G.γ-1)/(G.γ+1)
def pressure (p : Params) (G : StiffPhase.EOS) := (Crossing.up p).p+G.pInf

theorem height_pos : 0 < height G := by
  have hp := G.exponent
  exact div_pos (sub_pos.mpr hp) (by linarith)

theorem capacity_scaled (hρ : 0 < ρ) :
    capacity (blockMass (base p G hρ) a b) (stretch (base p G hρ)) (modulus (base p G hρ)) =
    ceiling p G a b := by
  let t := (standard p G).o.r
  change capacity (2*(b-a)*(ρ+ρ*t)) (height G) (pressure p G*ρ⁻¹) =
    capacity (2*(b-a)*(1+1*t)) (height G) (pressure p G*1⁻¹)
  rw [capacity,capacity]
  field_simp
  ring

theorem floor (hab : a < b) :
    14*(b-a)*(height G)^2*pressure p G/600 ≤ ceiling p G a b := by
  let t := (standard p G).o.r
  have ht : 0 < t := zero_lt_one.trans (standard p G).o.r_gt
  have hu := sub_pos.mpr hab
  have hp : 0 < pressure p G := add_pos_of_pos_of_nonneg (Crossing.up p).pressure G.stiff
  change _ ≤ capacity (2*(b-a)*(1+1*t)) (height G) (pressure p G*1⁻¹)
  rw [capacity,inv_one]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hu.le ht.le) (sq_nonneg (height G))) hp.le]

def reserve (G : StiffPhase.EOS) (a b k : ℝ) :=
  max 0 (600*k/(14*(b-a)*(height G)^2))

def raise (G : StiffPhase.EOS) (a b k : ℝ) : StiffPhase.EOS :=
  { G with pInf := G.pInf+reserve G a b k, stiff := add_nonneg G.stiff (le_max_left _ _) }

theorem raised (hab : a < b) (k : ℝ) : k ≤ ceiling p (raise G a b k) a b := by
  have ha := sub_pos.mpr hab
  have hb := height_pos G
  have hd : 0 < 14*(b-a)*height G^2 := by positivity
  have hu : 600*k/(14*(b-a)*height G^2) ≤ pressure p (raise G a b k) :=
    (le_max_right (0:ℝ) _).trans (by
      change reserve G a b k ≤ (Crossing.up p).p + (G.pInf + reserve G a b k)
      exact (le_add_of_nonneg_left G.stiff).trans
        (le_add_of_nonneg_left (Crossing.up p).pressure.le))
  apply le_trans _ (floor p (raise G a b k) hab)
  change k ≤ 14*(b-a)*height G^2*pressure p (raise G a b k)/600
  linarith only [(div_le_iff₀ hd).mp hu]

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.height_pos
#print axioms Kasumi.Impact.Atlas.Realization.capacity_scaled
#print axioms Kasumi.Impact.Atlas.Realization.floor
#print axioms Kasumi.Impact.Atlas.Realization.raised
