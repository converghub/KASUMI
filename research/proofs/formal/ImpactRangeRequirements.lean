import ImpactRangeTrial

/-! One fixed material test expressed by a sharp observation constraint, one lower and one upper load threshold. -/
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


def hot (t : Trial) (G : StiffPhase.EOS) (ρ : ℝ) :=
  if transverse t.c (closure t.S)ᶜ = 0 then
    material (standard t.p G) = surplus t*Real.sqrt ρ
  else
    material (standard t.p G) < surplus t*Real.sqrt ρ

theorem thermal (hρ : 0 < ρ) :
    Allowed (base t.p G hρ) t.c t.T t.a t.b t.S t.f (t.x 0) ↔ hot t G ρ := by
  have ht := Real.sqrt_pos.mpr hρ
  rw [specification t.time t.range.ordered,Share,
    and_iff_right (mul_pos (exposed t) (material_pos _)),hot,← inverse_sqrt t.p G hρ,surplus]
  change (if transverse t.c (closure t.S)ᶜ = 0 then
    t.x 0 = visible t.p t.c t.T t.a t.b t.S t.f + _ else
    visible t.p t.c t.T t.a t.b t.S t.f + _ < _) ↔ _
  split
  · rw [mul_left_inj' ht.ne',eq_div_iff (exposed t).ne']
    constructor <;> intro h <;> linarith
  rw [mul_lt_mul_iff_of_pos_right ht,lt_div_iff₀ (exposed t)]
  constructor <;> intro h <;> linarith

def volume (t : Trial) (G : StiffPhase.EOS) := 1+(standard t.p G).o.r

theorem volume_pos : 0 < volume t G := by
  unfold volume
  linarith [(standard t.p G).o.r_gt]

def loadBand (t : Trial) (G : StiffPhase.EOS) (ρ ν k : ℝ) :=
  load t ≤ ρ*(volume t G*ν*height G^4) ∧
    ρ*(load t*k^2) ≤ volume t G*ν*(pressure t.p G)^2

theorem load_iff (hρ : 0 < ρ) (hν : 0 < ν) (ht : aligned t ν k) :
    let r := base t.p G hρ
    Budget (blockMass r t.a t.b) t.T (stretch r) (modulus r) ν t.x ↔
      loadBand t G ρ ν k := by
  intro r
  have hw : 0 < 2*(t.b-t.a) := mul_pos two_pos (sub_pos.mpr t.range.ordered)
  have hb : blockMass r t.a t.b = 2*(t.b-t.a)*(ρ*volume t G) := by
    change 2*(t.b-t.a)*(ρ+ρ*(standard t.p G).o.r) = _
    rw [volume]
    ring
  rw [Budget,thermal_test ht.2 hν t.time ht.1.2.1,hb,loadBand,load,stress]
  apply and_congr
  · rw [div_le_iff₀ hw]
    change (_ ≤ _*height G^4) ↔ _
    ring_nf
  change (_ ≤ _*(pressure t.p G*ρ⁻¹)^2) ↔ _
  rw [← mul_le_mul_iff_of_pos_right hρ]
  conv_rhs => rw [← mul_le_mul_iff_of_pos_right hw]
  apply iff_of_eq
  congr 1 <;> field_simp <;> ring

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.thermal
#print axioms Kasumi.Impact.Atlas.Realization.volume_pos
#print axioms Kasumi.Impact.Atlas.Realization.load_iff
