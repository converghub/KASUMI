import ImpactResolvedGas
import ImpactAtlasJoint
import ImpactInterfaceIdentify

/-! The compressive branch can be evaluated from traces and the signed
mass flux per graph parameter volume. No fitted unit normal, propagation
speed or upstream label is an input to the reconstruction. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Resolved
open Coupled PhaseAffine Flow
open StiffPhase (EOS)

variable {l r : Body} {x : X} {a b : NormalTrace.State Axis} {g : EOS}
  {G : Graph} {n : Vec} {D A : ℝ} {d : GasDatum}

def excess (γ pInf : ℝ) (l r : Body) (x : X) :=
  let z := Real.log (l.p x + pInf) - γ * Real.log (l.ρ x)
  (r.p x + pInf - Real.exp (z + γ * Real.log (r.ρ x))) / ((γ-1) * r.ρ x)

def gasShock (d : GasDatum) (l r : Body) (x : X) (m : ℝ) :=
  if l.ρ x = r.ρ x ∨ l.p x = r.p x then 0 else
    let γ := readExponent d l r x
    let pInf := readOffset d l r x
    if 0 ≤ m then m * excess γ pInf l r x else -m * excess γ pInf r l x

theorem gas_zero (d : GasDatum) (l r : Body) (x : X) : gasShock d l r x 0 = 0 := by
  simp [gasShock]

theorem measured_flux (hf : Frame G x n D A) (hl : Interface.Gas g l x a n) :
    carrier G x l = A * NormalTrace.j n D a := by
  rw [carrier,area_normal hf,(Interface.normal_front hl D).1]

theorem upstream_left (h : FrontHeat.Oriented g n D a b) (hp : a.p < b.p) :
    FrontHeat.Admissible g n D a b ∧ 0 < NormalTrace.j n D a := by
  obtain ⟨hr,hn,he⟩ := FrontHeat.admissibility.mp h
  have t := FrontHeat.direction hr hn hp.le he
  refine ⟨t,?_⟩
  rcases t.2.2 with u|u
  · exact u.2
  exact (hp.ne u.1).elim

theorem upstream_right (h : FrontHeat.Oriented g n D a b) (hp : b.p < a.p) :
    FrontHeat.Admissible g (-n) (-D) b a ∧ NormalTrace.j n D a < 0 := by
  obtain ⟨hr,hn,he⟩ := FrontHeat.admissibility.mp h
  have t := FrontHeat.direction (FrontHeat.reverse_rh hr)
    (by simpa only [Pi.neg_apply,neg_sq] using hn) hp.le (by rwa [FrontHeat.reverse_entropy])
  refine ⟨t,?_⟩
  rcases t.2.2 with u|u
  · rw [hr.mass]
    have hu := u.2
    rwa [FrontHeat.reverse_j,neg_pos] at hu
  exact (hp.ne u.1).elim

theorem gas_direction (hf : Frame G x n D A) (hl : Interface.Gas g l x a n)
    (hr : Interface.Gas g r x b n) (h : FrontHeat.Oriented g n D a b) (hp : l.p x ≠ r.p x) :
    (l.p x < r.p x ↔ 0 < carrier G x l) ∧ (r.p x < l.p x ↔ carrier G x l < 0) := by
  simp only [hl.pressure,hr.pressure,FrontHeat.p,Ne,sub_left_inj,sub_lt_sub_iff_right,
    measured_flux hf hl] at hp ⊢
  rcases lt_or_gt_of_ne hp with ht|ht
  · have hm := mul_pos hf.area (upstream_left h ht).2
    exact ⟨iff_of_true ht hm,iff_of_false (not_lt.mpr ht.le) (not_lt.mpr hm.le)⟩
  have hm := mul_neg_of_pos_of_neg hf.area (upstream_right h ht).2
  exact ⟨iff_of_false (not_lt.mpr ht.le) (not_lt.mpr hm.le),iff_of_true ht hm⟩

theorem excess_exact {ν : Vec} (hl : Interface.Gas g l x a ν) (hr : Interface.Gas g r x b ν)
    (h : FrontHeat.Admissible g n D a b) (hp : a.p < b.p) :
    FrontHeat.shock g n D a b = NormalTrace.j n D a * excess g.γ g.pInf l r x := by
  have hh := (NormalTrace.reduce n h.2.1 (FrontHeat.equivalent.mp h.1) hp).2
  have ht := (StiffPhase.equivalent g _ _ _).mpr hh
  have hs := (StiffPhase.shock g _ _ _ ht (sub_lt_sub_right hp _)).2.2.2.1
  rw [FrontHeat.shock,StiffPhase.irreversible,←hs,StiffPhase.at_state]
  simp only [StiffPhase.e,StiffPhase.lift,HeatSplit.e,HeatSplit.lift,Jump.Gas.s,
    NormalTrace.localState,zero_div,add_zero,excess,gas_pressure hl,gas_pressure hr,
    hl.density,hr.density,sub_div]
  ring

theorem gas_exact (hf : Frame G x n D A) (hl : Interface.Gas g l x a n) (hr : Interface.Gas g r x b n)
    (h : FrontHeat.Oriented g n D a b) (hc : a.p ≠ b.p → Calibrated d g l r x) :
    gasShock d l r x (carrier G x l) = A * FrontHeat.shockBoth g n D a b := by
  by_cases hp : a.p = b.p
  · have hz := (FrontHeat.null (FrontHeat.admissibility.mp h).1 hp).2.2.1
    have he : l.p x = r.p x := by rw [hl.pressure,hr.pressure,FrontHeat.p,FrontHeat.p,hp]
    rw [gasShock,if_pos (Or.inr he),FrontHeat.shockBoth,if_pos hp.le,hz,mul_zero]
  specialize hc hp
  have hd : l.ρ x ≠ r.ρ x := by
    rw [hl.density,hr.density]
    exact density_jump h hp
  have he : l.p x ≠ r.p x := by
    rwa [hl.pressure,hr.pressure,FrontHeat.p,FrontHeat.p,Ne,sub_left_inj]
  rw [gasShock,if_neg (not_or.mpr ⟨hd,he⟩),FrontHeat.shockBoth]
  simp only [exponent_exact hl hr h hp hc,offset_exact hl hr h hp hc,measured_flux hf hl]
  rcases lt_or_gt_of_ne hp with ht|ht
  · obtain ⟨hv,hm⟩ := upstream_left h ht
    rw [if_pos (mul_pos hf.area hm).le,if_pos ht.le,excess_exact hl hr hv ht,mul_assoc]
  obtain ⟨hv,hm⟩ := upstream_right h ht
  rw [if_neg (not_le.mpr (mul_neg_of_pos_of_neg hf.area hm)),if_neg (not_le.mpr ht),
    excess_exact hr hl hv ht,FrontHeat.reverse_j,(FrontHeat.admissibility.mp h).1.mass,
    ←mul_neg,mul_assoc]

end Kasumi.Impact.Atlas.Resolved
#print axioms Kasumi.Impact.Atlas.Resolved.gas_zero
#print axioms Kasumi.Impact.Atlas.Resolved.measured_flux
#print axioms Kasumi.Impact.Atlas.Resolved.upstream_left
#print axioms Kasumi.Impact.Atlas.Resolved.upstream_right
#print axioms Kasumi.Impact.Atlas.Resolved.gas_direction
#print axioms Kasumi.Impact.Atlas.Resolved.excess_exact
#print axioms Kasumi.Impact.Atlas.Resolved.gas_exact
