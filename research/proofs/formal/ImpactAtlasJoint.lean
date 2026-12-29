import ImpactAtlasKinematics
import ImpactInterfaceIdentify

/-! Densities are per graph parameter volume. Pressure work is signed.
The mechanical surface load includes capillary force and power. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Flow
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

structure Rates where
  work : ℝ
  shock : ℝ
  slip : ℝ
  force : Vec
  power : ℝ

def silent : Rates := ⟨0,0,0,0,0⟩
def physical (a c s j : ℝ) (f : Vec) (h : ℝ) : Rates :=
  ⟨a*c,a*s,a*j,a • f,a*h⟩

def rightHand (g : Graph) (x : X) (l r : Body) (u : Rates) : Qty → ℝ
  | .mass => 0
  | .impulse i => u.force i
  | .energy => u.power
  | .caloric => u.work + u.shock + u.slip
  | .column k => transported g x l r k
  | .strain i k => swept g x l r i k

inductive Joint (g : Graph) (x : X) (l r : Body) : Rates → Prop
  | time (h : Instant g x l r) : Joint g x l r silent
  | moving {ν : Vec} {D a c s j : ℝ} {f : Vec} {e : ℝ} (frame : Frame g x ν D a)
      (h : Interface.Law l r x ν D c s j f e) : Joint g x l r (physical a c s j f e)

structure Transfer (g : Graph) (x : X) (l r : Body) (u : Rates) : Prop where
  mass : carrier g x r = carrier g x l
  impulse : ∀ i, transfer g x l r (.impulse i) = u.force i
  energy : transfer g x l r .energy = u.power
  heat : transfer g x l r .caloric = u.work + u.shock + u.slip

variable {g : Graph} {x : X} {l r : Body} {u : Rates}

theorem joint_transfer (h : Joint g x l r u) :
    Transfer g x l r u ∧ 0 ≤ u.shock ∧ 0 ≤ u.slip := by
  cases h with
  | time ht =>
    obtain ⟨hm,hp,he,hq⟩ := clock_transfer ht
    exact ⟨⟨sub_eq_zero.mp hm,hp,he,by simpa [silent] using hq⟩,le_rfl,le_rfl⟩
  | @moving ν D a c s j f e b t =>
    obtain ⟨hm,hp,he,hq,hs,hj⟩ := Interface.jump b.unit t
    refine ⟨⟨?_,fun i => ?_,?_,?_⟩,mul_nonneg b.area.le hs,mul_nonneg b.area.le hj⟩
    · rw [carrier,carrier,area_normal b,area_normal b,hm]
    · rw [transfer,row,row,area_normal b,area_normal b,←mul_sub,hp]
      rfl
    · rw [transfer,row,row,area_normal b,area_normal b,←mul_sub,he]
      rfl
    rw [transfer,row,row,area_normal b,area_normal b,←mul_sub,hq,physical]
    simp only [mul_add]

theorem observe_slip (h : Joint g x l r u) :
    u.slip = if carrier g x l = 0 then transfer g x l r .caloric else 0 := by
  cases h with
  | time ht => simp [silent,(clock_transfer ht).2.2.2]
  | @moving ν D a c s j f e b t =>
    rw [physical,Interface.slip_observable b.unit t,carrier,area_normal b,transfer,row,row,
      area_normal b,area_normal b]
    simp only [mul_eq_zero,b.area.ne',false_or,mul_ite,mul_sub,mul_zero]

theorem transfer_iff (ht : SameMaterial g x l r) :
    (∀ q, transfer g x l r q = rightHand g x l r u q) ↔
      Transfer g x l r u ∧ Compatible g x l r := by
  constructor
  · intro h
    have hm : carrier g x r = carrier g x l := sub_eq_zero.mp (h .mass)
    exact ⟨⟨hm,fun i => h (.impulse i),h .energy,h .caloric⟩,
      (crossing_kinematics hm ht).mp fun k => ⟨h (.column k),fun j => h (.strain j k)⟩⟩
  rintro ⟨h,hk⟩ q
  have t := (crossing_kinematics h.mass ht).mpr hk
  cases q with
  | mass => exact sub_eq_zero.mpr h.mass
  | impulse i => exact h.impulse i
  | energy => exact h.energy
  | caloric => exact h.heat
  | column k => exact (t k).1
  | strain j k => exact (t k).2 j

theorem transfer_from_law (ht : SameMaterial g x l r) (hk : Compatible g x l r)
    (h : Joint g x l r u) (q : Qty) :
    transfer g x l r q = rightHand g x l r u q :=
  (transfer_iff ht).mpr ⟨(joint_transfer h).1,hk⟩ q

end Kasumi.Impact.Atlas.Flow
#print axioms Kasumi.Impact.Atlas.Flow.joint_transfer
#print axioms Kasumi.Impact.Atlas.Flow.observe_slip
#print axioms Kasumi.Impact.Atlas.Flow.transfer_iff
#print axioms Kasumi.Impact.Atlas.Flow.transfer_from_law
