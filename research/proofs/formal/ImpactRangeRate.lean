import ImpactRangeTune

/-! All feasible shear rates form a closed interval. Its left endpoint is imposed by thermal stiffness. Its right endpoint is imposed by stretch. The endpoint test on the viscosity fixes one additional linear combination. -/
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


def Rate (B T J Q : ℝ) (x : Channels) (A : ℝ) :=
  10*T*A ≤ J^2 ∧ 60*demand x ≤ 7*B*T*A*Q

theorem time_criterion (hB : 0 < B) (hT : 0 < T) (hh : Produces B T d x) :
    T*d.k ≤ d.ν ↔ 7*x 2 ≤ 2*x 3 := by
  have ha := d.shear
  rw [←sub_nonneg,←sub_nonneg (b:=7*x 2),residual hh]
  rw [show 7*B*(d.ν-T*d.k)*T*d.α^2/3 = (7*B*T*d.α^2/3)*(d.ν-T*d.k) by ring]
  exact (mul_nonneg_iff_of_pos_left (show 0 < 7*B*T*d.α^2/3 by positivity)).symm

theorem rate_criterion (hB : 0 < B) (hT : 0 < T) (hh : Produces B T d x) :
    Safe T J Q d ↔ 7*x 2 ≤ 2*x 3 ∧ Rate B T J Q x d.α := by
  have ha := d.shear
  rw [Safe,time_criterion hB hT hh,Rate,demand_exact hh]
  have hm : 0 < 7*B*T*d.α := by positivity
  rw [show 60*(7*B*d.k*T^2*d.α^2/6) = 7*B*T*d.α*(10*T*d.k*d.α) by ring,
    mul_le_mul_iff_of_pos_left hm]

variable {ξ : ℝ} (he : ξ ∈ Ioo (0:ℝ) 1)
include he

theorem rate_image (hB : 0 < B) (hT : 0 < T) :
    (∃ d, Produces B T d x ∧ Safe T J Q d ∧ d.ξ = ξ ∧ d.α = A) ↔
      Tail x ∧ 0 < A ∧ Rate B T J Q x A := by
  constructor
  · rintro ⟨d,hh,hs,_,rfl⟩
    exact ⟨signs hB hT hh hs.1,d.shear,((rate_criterion hB hT hh).mp hs).2⟩
  rintro ⟨hx,ha,hs⟩
  have hh := tuned hB hT ha hx he
  exact ⟨_,hh,(rate_criterion hB hT hh).mpr ⟨hx.2.2.1,hs⟩,rfl,rfl⟩

theorem drive_image (hB : 0 < B) (hT : 0 < T) (hJ : 0 < J) :
    (∃ d, Produces B T d x ∧ Safe T J Q d ∧ d.ξ = ξ) ↔
      Tail x ∧ demand x ≤ capacity B J Q := by
  constructor
  · rintro ⟨d,hh,hs,_⟩
    exact ⟨signs hB hT hh hs.1,limit hB hT hh hs⟩
  rintro ⟨hx,hh⟩
  let A := J^2/(10*T)
  have heq : 10*T*A = J^2 := mul_div_cancel₀ _ (by positivity)
  have hh' : 7*B*T*A*Q = 60*capacity B J Q := by
    rw [capacity,←heq]
    ring
  have hA : Rate B T J Q x A :=
    ⟨heq.le,by rw [hh']; exact mul_le_mul_of_nonneg_left hh (by norm_num)⟩
  obtain ⟨d,hg,hs,hξ,_⟩ := (rate_image he hB hT).mpr ⟨hx,by unfold A; positivity,hA⟩
  exact ⟨d,hg,hs,hξ⟩

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.time_criterion
#print axioms Kasumi.Impact.Atlas.Realization.rate_criterion
#print axioms Kasumi.Impact.Atlas.Realization.rate_image
#print axioms Kasumi.Impact.Atlas.Realization.drive_image
