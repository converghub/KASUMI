import ImpactOffsetState

/-! The Rankine–Hugoniot conditions expressed in effective pressure do
not change. The additional energy B/ρ changes reversible work by the
specific-volume jump times B and the mass flux, leaving heat unchanged. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Offset
open Coupled PhaseAffine
open Crossing (Profile Params Side up down)

open Crossing (ν moving)

variable (B : ℝ) (f : Profile) (p : Params) (s : Side) (D : ℝ) (x : X)

def gas (hB : 0 ≤ B) : StiffPhase.EOS := ⟨p.γ,B,0,1,p.exponent,hB,one_pos⟩

theorem effective : (branch B f p s D).p x + B = s.p := sub_add_cancel _ _

theorem temperature (hB : 0 ≤ B) :
    (branch B f p s D).θ x =
      StiffPhase.temp (gas B p hB) (NormalTrace.localState ν (moving f s D x)) := by
  rw [StiffPhase.temp,show (gas B p hB).cv = 1 from rfl,div_one]
  rfl

theorem internal (hB : 0 ≤ B) :
    (branch B f p s D).e x =
      StiffPhase.e (gas B p hB) (NormalTrace.localState ν (moving f s D x)) := by
  rw [StiffPhase.e,show (gas B p hB).q = 0 from rfl,add_zero]
  rfl

theorem gas_branch (hB : 0 ≤ B) :
    Seam.Gas (gas B p hB) (branch B f p s D) x (moving f s D x) := by
  have h := Crossing.gas_branch f p s D x
  refine ⟨rfl,rfl,h.velocity,rfl,?_,rfl,fluid_stress B f p s D x,rfl⟩
  change Crossing.density f s x *
    ((Crossing.branch f p s D).e x + B / Crossing.density f s x) = _
  rw [mul_add,mul_div_cancel₀ _ (Crossing.rho_pos f s x).ne']
  change (Crossing.branch f p s D).ρ x * (Crossing.branch f p s D).e x + B = _
  rw [h.energy]
  simp [FrontHeat.U,gas,Crossing.gas]

theorem oriented (hB : 0 ≤ B) :
    FrontHeat.Oriented (gas B p hB) ν D (moving f (up p) D x) (moving f (down p) D x) := by
  obtain ⟨hr,hn,he⟩ := FrontHeat.admissibility.mp (Crossing.oriented f p D x)
  have hc := FrontHeat.equivalent.mp hr
  exact FrontHeat.admissibility.mpr ⟨FrontHeat.equivalent.mpr hc,hn,he⟩

def massFlux := NormalTrace.j ν D (moving f (up p) D x)

theorem mass_formula : massFlux f p D x = p.M / f.u (x 2) := by
  have h := FrontHeat.mass_shift ν (Crossing.shift D) 0 (Crossing.base f (up p) x)
  rw [Crossing.shift_rate,Crossing.normal_mass,show (up p).m = 1 from rfl,one_mul] at h
  exact h

def work := Crossing.work f p D x + massFlux f p D x * B *
  (1 / Crossing.density f (down p) x - 1 / Crossing.density f (up p) x)

def waveRate : Flow.Rates := Flow.physical 1 (work B f p D x) (Crossing.heat f p D x) 0 0 0

theorem work_eq (hB : 0 ≤ B) :
    FrontHeat.revBoth (gas B p hB) ν D (moving f (up p) D x) (moving f (down p) D x) =
      work B f p D x := by
  have hp : (moving f (up p) D x).p ≤ (moving f (down p) D x).p :=
    (Crossing.pressure_jump p).le
  simp only [work,Crossing.work,FrontHeat.revBoth,if_pos hp,FrontHeat.rev,massFlux,
    StiffPhase.reversible,StiffPhase.lift,StiffPhase.e,gas,Crossing.gas]
  change _ = _ + NormalTrace.j ν D (moving f (up p) D x) * B *
    (1 / (NormalTrace.localState ν (moving f (down p) D x)).ρ -
      1 / (NormalTrace.localState ν (moving f (up p) D x)).ρ)
  ring

theorem heat_eq (hB : 0 ≤ B) :
    FrontHeat.shockBoth (gas B p hB) ν D (moving f (up p) D x) (moving f (down p) D x) =
      Crossing.heat f p D x := by
  have hp : (moving f (up p) D x).p ≤ (moving f (down p) D x).p :=
    (Crossing.pressure_jump p).le
  simp only [Crossing.heat,FrontHeat.shockBoth,if_pos hp,FrontHeat.shock,
    StiffPhase.irreversible,StiffPhase.generated,StiffPhase.ratioP,StiffPhase.effective]
  simp only [StiffPhase.lift,gas,Crossing.gas,add_sub_add_right_eq_sub]

theorem energy_jump (hB : 0 ≤ B) :
    (waveRate B f p D x).work + (waveRate B f p D x).shock =
      massFlux f p D x * ((branch B f p (down p) D).e x - (branch B f p (up p) D).e x) := by
  have ht := oriented B f p D x hB
  have he := (FrontHeat.splitBoth ht).1
  rw [FrontHeat.identity,FrontHeat.identity,←(FrontHeat.admissibility.mp ht).1.mass,
    ←mul_sub,work_eq,heat_eq] at he
  simp only [waveRate,Flow.physical,one_mul,internal B f p _ D x hB]
  exact he.symm

theorem front (hB : 0 ≤ B) :
    Rail.Adjoins (Curved.shock D) x (region B f p (up p) D)
      (region B f p (down p) D) (waveRate B f p D x) := by
  have h := Interface.Law.front (Interface.toGas (gas_branch B f p _ D x hB) _)
    (Interface.toGas (gas_branch B f p _ D x hB) _) (oriented B f p D x hB)
  rw [work_eq,heat_eq] at h
  exact fun _ => ⟨fun _ => rfl,Flow.Joint.moving (Curved.shock_frame D x) h,
    fun _ hs => False.elim (Bool.false_ne_true hs)⟩

def workFactor := Crossing.reversibleFactor p + p.M * B * (1 / (down p).m - 1)

theorem work_formula : work B f p D x = workFactor B p * f.u (x 2) := by
  rw [work,Crossing.work_formula,mass_formula,workFactor,Crossing.density,Crossing.density,
    show (up p).m = 1 from rfl]
  have h := f.pos (x 2)
  have hm := (down p).density
  field_simp
  ring

theorem work_continuous : Continuous (work B f p D) := by
  rw [show work B f p D = _ from funext (work_formula B f p D)]
  exact continuous_const.mul (f.smooth.continuous.comp (continuous_apply _))

theorem wave_work : (waveRate B f p D x).work = work B f p D x := one_mul _

theorem wave_heat : (waveRate B f p D x).shock = Crossing.heat f p D x := one_mul _

theorem wave_positive : 0 < (waveRate B f p D x).shock := by
  rw [wave_heat]
  exact Crossing.heat_pos f p D x

end Kasumi.Impact.Atlas.Offset
#print axioms Kasumi.Impact.Atlas.Offset.effective
#print axioms Kasumi.Impact.Atlas.Offset.temperature
#print axioms Kasumi.Impact.Atlas.Offset.internal
#print axioms Kasumi.Impact.Atlas.Offset.gas_branch
#print axioms Kasumi.Impact.Atlas.Offset.oriented
#print axioms Kasumi.Impact.Atlas.Offset.mass_formula
#print axioms Kasumi.Impact.Atlas.Offset.work_eq
#print axioms Kasumi.Impact.Atlas.Offset.heat_eq
#print axioms Kasumi.Impact.Atlas.Offset.energy_jump
#print axioms Kasumi.Impact.Atlas.Offset.front
#print axioms Kasumi.Impact.Atlas.Offset.work_formula
#print axioms Kasumi.Impact.Atlas.Offset.work_continuous
#print axioms Kasumi.Impact.Atlas.Offset.wave_work
#print axioms Kasumi.Impact.Atlas.Offset.wave_heat
#print axioms Kasumi.Impact.Atlas.Offset.wave_positive
