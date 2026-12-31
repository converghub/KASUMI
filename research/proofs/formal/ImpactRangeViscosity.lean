import ImpactRangeRate

/-! Known positive viscosity. A linear and a rotated quadratic inequality replace the two stability tests without a square root. This yields a convex restriction on the three dissipative readings. -/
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


variable {ν ξ : ℝ}

def Budget (B T J Q ν : ℝ) (x : Channels) : Prop :=
  300*T*x 2 ≤ B*ν*J^4 ∧
  1200*ν*demand x^2 ≤ 49*B*T*Q^2*x 2

theorem rate_budget (hB : 0 < B) (hT : 0 < T) (hQ : 0 < Q) (hν : 0 < ν)
    (ha : 0 < A) (hx : Tail x) (hf : x 2 = B*ν*T*A^2/3) :
    Rate B T J Q x A ↔ Budget B T J Q ν x := by
  have hu : 0 < demand x := sub_pos.mpr hx.2.2.2.1
  rw [Rate,Budget,←sq_le_sq₀ (show 0 ≤ 10*T*A by positivity) (sq_nonneg J),
    ←sq_le_sq₀ (show 0 ≤ 60*demand x by positivity) (show 0 ≤ 7*B*T*A*Q by positivity)]
  apply and_congr
  · rw [←mul_le_mul_iff_of_pos_left (mul_pos hB hν),hf]
    ring_nf
  rw [←mul_le_mul_iff_of_pos_left (show 0 < ν/3 by positivity),hf]
  ring_nf

theorem viscosity_image (hB : 0 < B) (hT : 0 < T) (hQ : 0 < Q)
    (hν : 0 < ν) (he : ξ ∈ Ioo (0:ℝ) 1) :
    (∃ d, Produces B T d x ∧ Safe T J Q d ∧ d.ξ = ξ ∧ d.ν = ν) ↔
      Tail x ∧ Budget B T J Q ν x := by
  constructor
  · rintro ⟨d,hh,hs,_,rfl⟩
    have hx := signs hB hT hh hs.1
    exact ⟨hx,(rate_budget hB hT hQ hν d.shear hx hh.2.1).mp
      ((rate_criterion hB hT hh).mp hs).2⟩
  rintro ⟨hx,hb⟩
  let A := Real.sqrt (3*x 2/(B*ν*T))
  have hp := div_pos (mul_pos (show (0:ℝ)<3 by norm_num) hx.2.1)
    (mul_pos (mul_pos hB hν) hT)
  have ha : 0 < A := Real.sqrt_pos.mpr hp
  have hf : x 2 = B*ν*T*A^2/3 := by
    rw [show A = _ from rfl,Real.sq_sqrt hp.le,mul_div_cancel₀ _ (by positivity)]
    ring
  obtain ⟨d,hh,hs,hξ,hd⟩ := (rate_image he hB hT).mpr
    ⟨hx,ha,(rate_budget hB hT hQ hν ha hx hf).mpr hb⟩
  refine ⟨d,hh,hs,hξ,?_⟩
  rw [(fitted hB hT hh).1,hd,viscosity,hf]
  field_simp
  ring

theorem determined (hB : 0 < B) (hT : 0 < T) {u : Drive}
    (hh : Produces B T d x) (hu : Produces B T u x) (hn : d.ν = u.ν) (he : d.ξ = u.ξ) :
    d = u := by
  refine unique_drive hB hT hh hu ?_ he
  have ha := hh.2.1.symm.trans hu.2.1
  rw [hn] at ha
  exact (sq_eq_sq₀ d.shear.le u.shear.le).mp (mul_left_cancel₀
    (mul_pos (mul_pos hB u.viscosity) hT).ne' ((div_left_inj' (by norm_num : (3:ℝ) ≠ 0)).mp ha))

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.rate_budget
#print axioms Kasumi.Impact.Atlas.Realization.viscosity_image
#print axioms Kasumi.Impact.Atlas.Realization.determined
