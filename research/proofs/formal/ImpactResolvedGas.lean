import ImpactInterfaceGas

/-! A single nontrivial fluid jump fixes the stiff-pressure offset when the
exponent is known, and conversely. Two thermodynamically consistent
temperature traces can replace either calibration. The unaugmented gas
predicate has no temperature equation. All inputs below are physical
traces of the bodies, with the pressure offset removed. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Resolved
open Coupled PhaseAffine
open StiffPhase (EOS)

inductive GasDatum where
  | material (g : EOS)
  | exponent (γ : ℝ)
  | offset (pInf : ℝ)
  | temperatures

variable {l r : Body} {x : X} {a b : NormalTrace.State Axis} {g : EOS}
  {n ν : Vec} {D : ℝ}

def Temperature (g : EOS) (B : Body) (x : X) :=
  B.θ x = (B.p x + g.pInf) / ((g.γ-1) * B.ρ x) / g.cv

def Calibrated (d : GasDatum) (g : EOS) (l r : Body) (x : X) : Prop :=
  match d with
  | .material G => G = g
  | .exponent γ => γ = g.γ
  | .offset pInf => pInf = g.pInf
  | .temperatures => Temperature g l x ∧ Temperature g r x

theorem temperature_iff (hl : Interface.Gas g l x a ν) (n : Vec) :
    Temperature g l x ↔ l.θ x = StiffPhase.temp g (NormalTrace.localState n a) := by
  simp only [Temperature,hl.density,hl.pressure,FrontHeat.p,sub_add_cancel,
    StiffPhase.temp,HeatSplit.e,NormalTrace.localState]

def secant (l r : Body) (x : X) :=
  (r.p x - l.p x) * (r.ρ x + l.ρ x) / (r.ρ x - l.ρ x)

def slope (l r : Body) (x : X) :=
  (r.p x - l.p x) / (r.ρ x * r.θ x - l.ρ x * l.θ x)

def readOffset (d : GasDatum) (l r : Body) (x : X) :=
  match d with
  | .material g => g.pInf
  | .exponent γ => (secant l r x / γ - (l.p x + r.p x)) / 2
  | .offset pInf => pInf
  | .temperatures => slope l r x * (l.ρ x * l.θ x) - l.p x

def readExponent (d : GasDatum) (l r : Body) (x : X) :=
  secant l r x / (l.p x + r.p x + 2 * readOffset d l r x)

def readCapacity (l r : Body) (x : X) :=
  slope l r x / (readExponent .temperatures l r x - 1)

def readReference (d : GasDatum) (l r : Body) (x : X) :=
  let p := readOffset d l r x
  l.e x - ((l.p x + p) / (readExponent d l r x - 1) + p) / l.ρ x

theorem gas_pressure (hl : Interface.Gas g l x a ν) : l.p x + g.pInf = a.p := by
  rw [hl.pressure,FrontHeat.p,sub_add_cancel]

theorem ratio_identity (h : FrontHeat.Oriented g n D a b) (hp : a.p ≠ b.p) :
    g.γ * (a.p + b.p) * (b.ρ - a.ρ) = (b.p - a.p) * (b.ρ + a.ρ) := by
  obtain ⟨hr,hn,_⟩ := FrontHeat.admissibility.mp h
  rcases lt_or_gt_of_ne hp with ht|ht
  · have hh := (NormalTrace.reduce n hn (FrontHeat.equivalent.mp hr) ht).2
    have he := (Hugoniot.ratio_iff g.exponent).mp (Hugoniot.derive g.exponent hh ht).2.2.1
    simp only [Hugoniot.coef,NormalTrace.localState] at he
    linear_combination he
  have hn' : (∑ i, (-n) i ^ 2) = 1 := by simpa only [Pi.neg_apply,neg_sq] using hn
  have hh := (NormalTrace.reduce (-n) hn'
    (FrontHeat.equivalent.mp (FrontHeat.reverse_rh hr)) ht).2
  have he := (Hugoniot.ratio_iff g.exponent).mp (Hugoniot.derive g.exponent hh ht).2.2.1
  simp only [Hugoniot.coef,NormalTrace.localState] at he
  linear_combination -he

theorem density_jump (h : FrontHeat.Oriented g n D a b) (hp : a.p ≠ b.p) :
    a.ρ ≠ b.ρ := by
  intro he
  have hv := ratio_identity h hp
  rw [←he,sub_self,mul_zero] at hv
  exact (mul_ne_zero (sub_ne_zero.mpr hp.symm) (add_pos a.density a.density).ne') hv.symm

theorem secant_exact (hl : Interface.Gas g l x a ν) (hr : Interface.Gas g r x b ν)
    (h : FrontHeat.Oriented g n D a b) (hp : a.p ≠ b.p) :
    secant l r x = g.γ * (a.p + b.p) := by
  rw [secant,hl.density,hr.density,hl.pressure,hr.pressure,FrontHeat.p,FrontHeat.p,
    sub_sub_sub_cancel_right,div_eq_iff (sub_ne_zero.mpr (density_jump h hp).symm)]
  exact (ratio_identity h hp).symm

theorem temperature_pressure (hl : Interface.Gas g l x a ν) (ht : Temperature g l x) :
    (g.γ - 1) * g.cv * (l.ρ x * l.θ x) = a.p := by
  have hc := g.capacity
  have hg := sub_pos.mpr g.exponent
  have hρ := a.density
  rw [ht,gas_pressure hl,hl.density]
  field_simp
  ring

theorem slope_exact (hl : Interface.Gas g l x a ν) (hr : Interface.Gas g r x b ν)
    (hp : a.p ≠ b.p) (ht : Temperature g l x) (hu : Temperature g r x) :
    r.ρ x * r.θ x ≠ l.ρ x * l.θ x ∧ slope l r x = (g.γ - 1) * g.cv := by
  have hv : (g.γ - 1) * g.cv * (r.ρ x * r.θ x - l.ρ x * l.θ x) = b.p - a.p := by
    rw [mul_sub,temperature_pressure hr hu,temperature_pressure hl ht]
  have hd := right_ne_zero_of_mul (hv.symm ▸ sub_ne_zero.mpr hp.symm :
    (g.γ - 1) * g.cv * (r.ρ x * r.θ x - l.ρ x * l.θ x) ≠ 0)
  refine ⟨sub_ne_zero.mp hd,?_⟩
  rw [slope,div_eq_iff hd,hv,hl.pressure,hr.pressure,FrontHeat.p,FrontHeat.p,
    sub_sub_sub_cancel_right]

theorem offset_exact {d : GasDatum} (hl : Interface.Gas g l x a ν) (hr : Interface.Gas g r x b ν)
    (h : FrontHeat.Oriented g n D a b) (hp : a.p ≠ b.p) (hc : Calibrated d g l r x) :
    readOffset d l r x = g.pInf := by
  cases d with
  | material G => exact congrArg StiffPhase.EOS.pInf (show G = g from hc)
  | exponent γ =>
    change γ = g.γ at hc
    rw [readOffset,hc,secant_exact hl hr h hp,
      mul_div_cancel_left₀ _ (zero_lt_one.trans g.exponent).ne',
      hl.pressure,hr.pressure,FrontHeat.p,FrontHeat.p]
    ring
  | offset pInf => exact hc
  | temperatures =>
    rw [readOffset,(slope_exact hl hr hp hc.1 hc.2).2,temperature_pressure hl hc.1,
      hl.pressure,FrontHeat.p]
    ring

theorem exponent_exact {d : GasDatum} (hl : Interface.Gas g l x a ν) (hr : Interface.Gas g r x b ν)
    (h : FrontHeat.Oriented g n D a b) (hp : a.p ≠ b.p) (hc : Calibrated d g l r x) :
    readExponent d l r x = g.γ := by
  have he : l.p x + r.p x + 2 * g.pInf = a.p + b.p := by
    linear_combination gas_pressure hl + gas_pressure hr
  rw [readExponent,offset_exact hl hr h hp hc,he,secant_exact hl hr h hp,
    mul_div_cancel_right₀ _ (add_pos a.pressure b.pressure).ne']

theorem reference_exact {d : GasDatum} (hl : Interface.Gas g l x a ν) (hr : Interface.Gas g r x b ν)
    (h : FrontHeat.Oriented g n D a b) (hp : a.p ≠ b.p) (hc : Calibrated d g l r x) :
    readReference d l r x = g.q := by
  have hd : 0 < l.ρ x := hl.density.symm ▸ a.density
  have he := hl.energy
  rw [FrontHeat.U,←hl.density] at he
  simp only [readReference,offset_exact hl hr h hp hc,exponent_exact hl hr h hp hc,
    gas_pressure hl]
  rw [sub_eq_iff_eq_add',←sub_eq_iff_eq_add,eq_div_iff hd.ne']
  linarith only [he]

theorem thermometry_exact (hl : Interface.Gas g l x a ν) (hr : Interface.Gas g r x b ν)
    (h : FrontHeat.Oriented g n D a b) (hp : a.p ≠ b.p)
    (ht : Temperature g l x) (hu : Temperature g r x) :
    readExponent .temperatures l r x = g.γ ∧ readOffset .temperatures l r x = g.pInf ∧
      readReference .temperatures l r x = g.q ∧ readCapacity l r x = g.cv := by
  have hc : Calibrated .temperatures g l r x := ⟨ht,hu⟩
  refine ⟨exponent_exact hl hr h hp hc,offset_exact hl hr h hp hc,
    reference_exact hl hr h hp hc,?_⟩
  rw [readCapacity,exponent_exact hl hr h hp hc,(slope_exact hl hr hp ht hu).2,
    mul_div_cancel_left₀ _ (sub_pos.mpr g.exponent).ne']

end Kasumi.Impact.Atlas.Resolved
#print axioms Kasumi.Impact.Atlas.Resolved.temperature_iff
#print axioms Kasumi.Impact.Atlas.Resolved.gas_pressure
#print axioms Kasumi.Impact.Atlas.Resolved.ratio_identity
#print axioms Kasumi.Impact.Atlas.Resolved.density_jump
#print axioms Kasumi.Impact.Atlas.Resolved.secant_exact
#print axioms Kasumi.Impact.Atlas.Resolved.temperature_pressure
#print axioms Kasumi.Impact.Atlas.Resolved.slope_exact
#print axioms Kasumi.Impact.Atlas.Resolved.offset_exact
#print axioms Kasumi.Impact.Atlas.Resolved.exponent_exact
#print axioms Kasumi.Impact.Atlas.Resolved.reference_exact
#print axioms Kasumi.Impact.Atlas.Resolved.thermometry_exact
