import ImpactRangeDensitySet

/-! Closed safety interval from the two independent shear inequalities. Every density in its intersection with the heat constraint gives an actual field. -/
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

variable (t : Trial) (G : StiffPhase.EOS)


def least (t : Trial) (G : StiffPhase.EOS) (ν : ℝ) :=
  load t/(volume t G*ν*height G^4)
def most (t : Trial) (G : StiffPhase.EOS) (ν k : ℝ) :=
  volume t G*ν*(pressure t.p G)^2/(load t*k^2)

theorem least_pos (hν : 0 < ν) (ht : Tail t.x) : 0 < least t G ν :=
  div_pos (load_pos t ht) (mul_pos (mul_pos (volume_pos t G) hν) (pow_pos (height_pos G) 4))

theorem loadBand_iff (hν : 0 < ν) (hk : 0 < k) (ht : Tail t.x) :
    loadBand t G ρ ν k ↔ ρ ∈ Icc (least t G ν) (most t G ν k) := by
  rw [loadBand,mem_Icc,least,most,
    div_le_iff₀ (mul_pos (mul_pos (volume_pos t G) hν) (pow_pos (height_pos G) 4)),
    le_div_iff₀ (mul_pos (load_pos t ht) (sq_pos_of_pos hk))]

def compatible (t : Trial) (G : StiffPhase.EOS) (ν k : ℝ) : Set ℝ :=
  {ρ | aligned t ν k ∧ 0 < surplus t ∧ ρ ∈ heatDensities t G ∧
    ρ ∈ Icc (least t G ν) (most t G ν k)}

theorem compatible_pos (hν : 0 < ν) (hc : ρ ∈ compatible t G ν k) : 0 < ρ :=
  (least_pos t G hν hc.1.1).trans_le hc.2.2.2.1

theorem density_set (hρ : 0 < ρ) (hν : 0 < ν) (hk : 0 < k)
    (he : ξ ∈ Ioo (0:ℝ) 1) :
    Pinned t G hρ ν k ξ ↔ ρ ∈ compatible t G ν k := by
  rw [pinned_iff t G hρ hν he,heatDensities_iff t G hρ,compatible,mem_setOf_eq,and_assoc]
  apply and_congr_right
  intro ht
  rw [loadBand_iff t G hν hk ht.1]

theorem interval (hν : 0 < ν) (hk : 0 < k) (he : ξ ∈ Ioo (0:ℝ) 1) :
    ∃ C : Set ℝ, OrdConnected C ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ), Pinned t G hρ ν k ξ ↔ ρ ∈ C := by
  refine ⟨compatible t G ν k,?_,fun _ hp => density_set t G hp hν hk he⟩
  have hh : OrdConnected (heatDensities t G) := by
    unfold heatDensities
    split
    · exact ordConnected_singleton
    exact ordConnected_Ioi
  refine ⟨?_⟩
  intro x hx y hy z hz
  exact ⟨hx.1,hx.2.1,hh.out hx.2.2.1 hy.2.2.1 hz,
    hx.2.2.2.1.trans hz.1,hz.2.trans hy.2.2.2.2⟩

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.least_pos
#print axioms Kasumi.Impact.Atlas.Realization.loadBand_iff
#print axioms Kasumi.Impact.Atlas.Realization.compatible_pos
#print axioms Kasumi.Impact.Atlas.Realization.density_set
#print axioms Kasumi.Impact.Atlas.Realization.interval
