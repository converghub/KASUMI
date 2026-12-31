import ImpactRangeAir

/-! Eliminate the shear and the spring from the two solid stability margins. J is a lower stretch bound and Q is the thermal modulus per reference density. This uses the specified sufficient time horizon. -/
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


def Tail (x : Channels) : Prop :=
  0 < x 1 ∧ 0 < x 2 ∧ 7*x 2 ≤ 2*x 3 ∧ x 3 < 7*x 2 ∧ 0 < x 4

def Admissible (x : Channels) : Prop := 0 < x 0 ∧ Tail x

def demand (x : Channels) := 7*x 2-x 3

def capacity (B J Q : ℝ) := 7*B*J^2*Q/600

def Safe (T J Q : ℝ) (d : Drive) :=
  T*d.k ≤ d.ν ∧ 10*T*d.α ≤ J^2 ∧ 10*T*d.k*d.α ≤ Q

def Produces (B T : ℝ) (d : Drive) (x : Channels) :=
  x 1 = B*fade T*d.W^2 ∧ x 2 = B*d.ν*T*d.α^2/3 ∧
  x 3 = B*(d.ν*T-d.k*T^2/2)*d.α^2*7/3 ∧ x 4 = B*d.ν*T*d.α*d.V

theorem horizon_iff :
    T ≤ Rail.horizon r ↔ Safe T (Rail.minStretch (r.material true))
      ((r.material true).P*(r.material true).ρ⁻¹) r.d := by
  have ha := r.d.shear
  have hk := r.d.stiffness
  simp only [Rail.horizon,Rail.solidTime,le_min_iff,le_div_iff₀ hk,le_div_iff₀
    (show 0 < 10*r.d.α by positivity),le_div_iff₀ (show 0 < 10*r.d.k*r.d.α by positivity)]
  rw [show T*(10*r.d.α) = 10*T*r.d.α by ring,show T*(10*r.d.k*r.d.α) = 10*T*r.d.k*r.d.α by ring]
  rfl

theorem demand_exact (hh : Produces B T d x) :
    demand x = 7*B*d.k*T^2*d.α^2/6 := by rw [demand,hh.2.1,hh.2.2.1]; ring

theorem residual (hh : Produces B T d x) :
    2*x 3 - 7*x 2 = 7*B*(d.ν-T*d.k)*T*d.α^2/3 := by rw [hh.2.1,hh.2.2.1]; ring

theorem signs (hB : 0 < B) (hT : 0 < T) (hh : Produces B T d x) (ht : T*d.k ≤ d.ν) :
    Tail x := by
  have ha := d.shear
  have hw := d.drift
  have hn := d.viscosity
  have hk := d.stiffness
  have hv := d.slip
  have he := fade_pos hT
  refine ⟨by rw [hh.1]; positivity,by rw [hh.2.1]; positivity,sub_nonneg.mp ?_,?_,
    by rw [hh.2.2.2]; positivity⟩
  · rw [residual hh]
    have hm := sub_nonneg.mpr ht
    positivity
  apply sub_pos.mp
  rw [←show demand x = 7*x 2-x 3 from rfl,demand_exact hh]
  positivity

theorem limit (hB : 0 < B) (hT : 0 < T) (hh : Produces B T d x) (hs : Safe T J Q d) :
    demand x ≤ capacity B J Q := by
  have ha := d.shear
  have hk := d.stiffness
  have hp := mul_le_mul hs.2.1 hs.2.2 (by positivity) (sq_nonneg J)
  rw [demand_exact hh,capacity]
  linarith only [mul_le_mul_of_nonneg_left hp hB.le]

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.horizon_iff
#print axioms Kasumi.Impact.Atlas.Realization.demand_exact
#print axioms Kasumi.Impact.Atlas.Realization.residual
#print axioms Kasumi.Impact.Atlas.Realization.signs
#print axioms Kasumi.Impact.Atlas.Realization.limit
