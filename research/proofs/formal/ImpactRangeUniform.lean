import ImpactRangeMargins

/-! One density, one pressure offset and prescribed viscosity and elastic constants for a whole collection. The choices use only an upper bound on normalized shear and a lower bound on normalized shock heat. -/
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


def wall (r : Rig) (ν : ℝ) :=
  (Rail.density r false + Rail.density r true)*ν*stretch r^4

def stress (T a b : ℝ) (x : Channels) := 300*T*x 2/(2*(b-a))

theorem window_iff (hab : a < b) :
    stress T a b x ≤ wall r ν ↔ 300*T*x 2 ≤ blockMass r a b*ν*stretch r^4 := by
  rw [stress,div_le_iff₀ (mul_pos two_pos (sub_pos.mpr hab)),wall,blockMass]
  ring_nf

theorem thick (hρ : 0 < ρ) (hν : 0 < ν) :
    ρ*ν*height G^4 ≤ wall (base p G hρ) ν := by
  have hu := zero_lt_one.trans (base p G hρ).o.r_gt
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_pos hρ hu).le) hν.le) (pow_nonneg (height_pos G).le _)

def infill (G : StiffPhase.EOS) (hρ : 0 < ρ) (hk : 0 < k) : StiffPhase.EOS :=
  {G with
    pInf := G.pInf + 1 + ρ*(k*height G^2)
    stiff := add_nonneg (add_nonneg G.stiff zero_le_one) (by positivity) }

theorem hardened (hρ : 0 < ρ) (hk : 0 < k) :
    let r := base p (infill G hρ hk) hρ
    k*stretch r^2 ≤ modulus r := by
  intro r
  change k*height G^2 ≤ ((Crossing.up p).p + (G.pInf+1+ρ*(k*height G^2)))*ρ⁻¹
  rw [←div_eq_mul_inv,le_div_iff₀ hρ]
  linarith only [(Crossing.up p).pressure,G.stiff]

theorem density_budget (hD : 0 < D) (hν : 0 < ν) (L : ℝ) {Z : ℝ} (hz : 0 < Z) :
    ∃ (ρ : ℝ) (_ : 0 < ρ), Z ≤ D*Real.sqrt ρ ∧
      L ≤ ρ*ν*height G^4 := by
  let ρ := max ((Z/D)^2) (L/(ν*height G^4))
  have ha : (Z/D)^2 ≤ ρ := le_max_left _ _
  have hp := (sq_pos_of_pos (div_pos hz hD)).trans_le ha
  refine ⟨ρ,hp,?_,?_⟩
  · rw [mul_comm D,←div_le_iff₀ hD]
    exact (Real.sqrt_sq (div_pos hz hD).le).symm.le.trans (Real.sqrt_le_sqrt ha)
  rw [mul_assoc,←div_le_iff₀ (mul_pos hν (pow_pos (height_pos G) 4))]
  exact le_max_right _ _

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.window_iff
#print axioms Kasumi.Impact.Atlas.Realization.thick
#print axioms Kasumi.Impact.Atlas.Realization.hardened
#print axioms Kasumi.Impact.Atlas.Realization.density_budget
