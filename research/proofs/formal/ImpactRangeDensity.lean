import ImpactRangeMaterial

/-! Independent control of the material shock heat by a change of reference density. The compression ratio and the stability budget stay fixed. Both condensed phases use one common equation of state in this construction. -/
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


def seed : Drive :=
  ⟨1,1,1,1,1,1/2,one_pos,one_pos,one_pos,one_pos,one_pos,by norm_num,by norm_num⟩

def base (p : Params) (G : StiffPhase.EOS) (hρ : 0 < ρ) := Rail.build seed p 0 G hρ
def standard (p : Params) (G : StiffPhase.EOS) := base p G one_pos

theorem material_pos (r : Rig) : 0 < material r :=
  add_pos (Rail.shock_pos _ _) (Rail.shock_pos _ _)

theorem inverse_sqrt (hρ : 0 < ρ) :
    material (base p G hρ) * Real.sqrt ρ = material (standard p G) := by
  let K := (standard p G).o.K
  have he : (base p G hρ).o.speed * Real.sqrt ρ = (standard p G).o.speed := by
    change Real.sqrt (ρ*K)/ρ*Real.sqrt ρ = Real.sqrt (1*K)/1
    rw [Real.sqrt_mul hρ.le,one_mul,div_one,div_mul_eq_mul_div,mul_right_comm,←sq,
      Real.sq_sqrt hρ.le,mul_div_cancel_left₀ _ hρ.ne']
  have hu : (base p G hρ).o.factor * Real.sqrt ρ = (standard p G).o.factor := by
    rw [Shot.factor,div_mul_eq_mul_div,mul_right_comm,he]
    rfl
  rw [material,material,add_mul,Shot.loss,Shot.loss,Shot.loss,Shot.loss]
  rw [mul_right_comm,hu,mul_right_comm (base p G hρ).o.factor,hu]
  rfl

theorem density_for (hh : 0 < h) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ), material (base p G hρ) = h := by
  let s := material (standard p G)
  have hp : 0 < s := material_pos _
  have ha := div_pos hp hh
  have hρ := sq_pos_of_pos ha
  refine ⟨_,hρ,?_⟩
  apply mul_right_cancel₀ ha.ne'
  have he := inverse_sqrt p G hρ
  rw [Real.sqrt_sq ha.le] at he
  rw [he,mul_div_cancel₀ _ hh.ne']

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.material_pos
#print axioms Kasumi.Impact.Atlas.Realization.inverse_sqrt
#print axioms Kasumi.Impact.Atlas.Realization.density_for
