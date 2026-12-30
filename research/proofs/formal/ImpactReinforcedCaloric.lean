import ImpactReinforcedReference
import ImpactReinforcedInterpolation

/-! Volume corrections preserve every entropy derivative of the
caloric chart. At the selected volumes they also preserve the pressure
and energy for every entropy. Both parts of the shock heat split
survive unchanged, including on the substituted elastic material. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Interface (Caloric SolidState SolidFront heating isentropic volume)
open Interface.Germ (Warm)
open scoped ContDiff

def correctedChart (u : Caloric) (f : ℝ → ℝ) : Caloric where
  U := fun τ s => u.U τ s + f τ
  increases := fun τ ht _ _ hs => add_lt_add_right (u.increases τ ht hs) _

variable {f : ℝ → ℝ} {u : Caloric} {ε a b w z τ : ℝ} {l r : Body}
  {x : X} {ν : Vec} {D : ℝ}

theorem correction_value (h : AtVolume f τ w) : f τ = 0 := by
  rw [h.eq_of_nhds]
  simp [centered]

theorem correction_slope (h : AtVolume f τ w) : HasDerivAt f 0 τ := by
  apply HasDerivAt.congr_of_eventuallyEq _ h
  simpa only [sub_self,mul_zero] using (centered_deriv τ τ).const_mul w

theorem corrected_value (h : AtVolume f τ w) (s : ℝ) :
    (correctedChart u f).U τ s = u.U τ s := by
  simp only [correctedChart,correction_value h,add_zero]

theorem corrected_temperature (u : Caloric) (f : ℝ → ℝ) (τ s : ℝ) :
    deriv ((correctedChart u f).U τ) s = deriv (u.U τ) s := deriv_add_const (f := u.U τ) (f τ)

theorem corrected_warm (u : Caloric) (f : ℝ → ℝ) : Warm (correctedChart u f) ↔ Warm u := by
  simp only [Warm,corrected_temperature]

theorem corrected_smooth (h : Small f ε) (hu : Interface.Germ.Smooth u) :
    Interface.Germ.Smooth (correctedChart u f) :=
  hu.add (h.smooth.comp contDiff_fst).contDiffOn

theorem corrected_distance (h : Small f ε) {τ s : ℝ}
    (hu : DifferentiableAt ℝ (fun y => u.U y s) τ) :
    |(correctedChart u f).U τ s - u.U τ s| +
      |deriv (fun y => (correctedChart u f).U y s) τ - deriv (fun y => u.U y s) τ| < ε := by
  simp only [correctedChart,deriv_add hu (h.smooth.differentiable (by simp) τ),
    add_sub_cancel_left]
  exact h.close τ

theorem corrected_state (h : SolidState l x ν u a) (hf : AtVolume f (volume l x) w) :
    SolidState l x ν (correctedChart u f) a := by
  refine ⟨h.solid,h.density,h.orientation,h.temperature,h.energy.trans (corrected_value hf a).symm,
    h.thermal.add_const (f (volume l x)),?_,h.adiabatic,h.inviscid⟩
  simpa only [add_zero] using h.pressure.add (correction_slope hf)

theorem corrected_heating (l r : Body) (x : X) (ν : Vec) (D : ℝ)
    (u : Caloric) (a b : ℝ) (f : ℝ → ℝ) :
    heating l r x ν D (correctedChart u f) a b = heating l r x ν D u a b := by
  simp only [heating,correctedChart,add_sub_add_right_eq_sub]

theorem corrected_work (ν : Vec) (D : ℝ) (u : Caloric) (a b : ℝ)
    (hl : AtVolume f (volume l x) w) (hr : AtVolume f (volume r x) z) :
    isentropic l r x ν D (correctedChart u f) a b = isentropic l r x ν D u a b := by
  simp only [isentropic,corrected_value hl,corrected_value hr]

theorem corrected_front (h : SolidFront l r x ν D u a b)
    (hl : AtVolume f (volume l x) w) (hr : AtVolume f (volume r x) z) :
    SolidFront l r x ν D (correctedChart u f) a b :=
  ⟨corrected_state h.left hl,corrected_state h.right hr,h.potential,h.commonW,h.commonP,
    h.massReference,h.direction,h.crossing,h.mass,h.hadamard,h.impulse,h.hugoniot,h.entropy⟩

theorem both_fronts {S : Material} (h : SolidFront l r x ν D u a b)
    (hl : AtVolume f (volume l x) w) (hr : AtVolume f (volume r x) z)
    (hL : Agreement S l) (hR : Agreement S r) :
    let L := body S l
    let R := body S r
    let v := correctedChart u f
    SolidFront L R x ν D v a b ∧ heating L R x ν D v a b = heating l r x ν D u a b ∧
      isentropic L R x ν D v a b = isentropic l r x ν D u a b :=
  ⟨solid_front hL hR (corrected_front h hl hr),corrected_heating l r x ν D u a b f,
    corrected_work ν D u a b hl hr⟩

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.correction_value
#print axioms Kasumi.Impact.Atlas.Reinforced.correction_slope
#print axioms Kasumi.Impact.Atlas.Reinforced.corrected_value
#print axioms Kasumi.Impact.Atlas.Reinforced.corrected_temperature
#print axioms Kasumi.Impact.Atlas.Reinforced.corrected_warm
#print axioms Kasumi.Impact.Atlas.Reinforced.corrected_smooth
#print axioms Kasumi.Impact.Atlas.Reinforced.corrected_distance
#print axioms Kasumi.Impact.Atlas.Reinforced.corrected_state
#print axioms Kasumi.Impact.Atlas.Reinforced.corrected_heating
#print axioms Kasumi.Impact.Atlas.Reinforced.corrected_work
#print axioms Kasumi.Impact.Atlas.Reinforced.corrected_front
#print axioms Kasumi.Impact.Atlas.Reinforced.both_fronts
