import ImpactRimEntropyCurrent

/-! The offset changes both pressure and internal energy, preserving
effective pressure. The gas and offset liquid therefore transport the
same specific entropy with no conductive term. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

open Crossing (Params Side up down ν moving)
variable (f : Profile) (p : Params) (s : Side) (D : ℝ) (x : X)

def coldEntropy := Real.log s.p - p.γ * Real.log (Crossing.density f s x)

def coldCurrent : Current :=
  fun k z => mass (Crossing.branch f p s D) k z * coldEntropy f p s z

theorem cold_smooth (k : Slot) : ContDiff ℝ 1 (coldCurrent f p s D k) := by
  have hr : ContDiff ℝ 1 (Crossing.density f s) :=
    contDiff_const.div ((Curved.sound_smooth f).pow 2) (fun z => (pow_pos (f.pos _) 2).ne')
  have hm : ContDiff ℝ 1 (mass (Crossing.branch f p s D) k) :=
    Curved.region_smooth f p s D () .mass k
  exact hm.mul (contDiff_const.sub (contDiff_const.mul
    (hr.log (fun z => (Crossing.rho_pos f s z).ne'))))

theorem cold_divergence : divergence (coldCurrent f p s D) x = 0 := by
  apply Crossing.frozen x (fun k => (cold_smooth f p s D k).differentiable le_rfl x)
  intro k t
  simp only [coldCurrent,mass,Crossing.components]
  fin_cases k <;> simp +decide [Crossing.branch,Crossing.speed,Crossing.density,coldEntropy,
    ray,basis,ν,Pi.single_apply]

theorem cold_normal : normal (fun t => coldCurrent f p t D) (shock D) s x =
    FrontHeat.entropyFlux (Crossing.gas p) ν D (moving f s D x) := by
  change Flow.through (shock D) x (coldCurrent f p s D) = _
  unfold coldCurrent
  rw [Flow.area_normal (Curved.shock_frame D x),one_mul,Interface.normal_mul,
    (Interface.normal_gas (Crossing.gas_branch f p s D x) ν D).1,FrontHeat.entropyFlux]
  change _ * _ = _ * (1 * coldEntropy f p s x)
  rw [one_mul]

theorem cold_front :
    0 < normal (fun t => coldCurrent f p t D) (shock D) (down p) x -
      normal (fun t => coldCurrent f p t D) (shock D) (up p) x := by
  obtain ⟨hr,hn,he⟩ := FrontHeat.admissibility.mp (Crossing.oriented f p D x)
  rw [cold_normal,cold_normal]
  exact (FrontHeat.strict_iff (FrontHeat.direction hr hn (Crossing.pressure_jump p).le he)).2.mpr
    (Crossing.pressure_jump p)

variable (r : Rig) (c : Arc) (i j : Bool)

theorem air_entropy : specificEntropy r c i (air r j f) x =
    coldEntropy f r.p (sideState r j) x := by
  obtain ⟨hg,hl⟩ := air_data r f c i j x
  rw [specificEntropy,hg,hl,div_one]
  simp [specific,air,Film.mirror,Crossing.branch,Crossing.gas,coldEntropy]

theorem liquid_entropy : specificEntropy r c i (liquid r f c j) x =
    coldEntropy f r.p (sideState r j) x := by
  obtain ⟨hg,hl⟩ := liquid_data r f c i j x
  rw [specificEntropy,hg,hl,div_one]
  simp [specific,liquid,Offset.region,Film.mirror,Offset.branch,Crossing.branch,Offset.gas,
    coldEntropy]

theorem insulated_current (m : Flow.State Bool)
    (hr : m.resistance 0 false true = 0) (hq : ∀ z, (m.phase i).q z = 0) :
    continuedCurrent r c i m = entropyCurrent r c i m ∧
    entropyCurrent r c i m = fun k z => mass (m.phase i) k z * specificEntropy r c i m z := by
  constructor
  · funext k z
    simp [continuedCurrent,entropyCurrent,specificEntropy,guardedLabel,thermalLabel,hr]
  funext k z
  cases k using Fin.cases <;> simp [entropyCurrent,hq]

theorem air_current :
    continuedCurrent r c i (air r j f) = coldCurrent f r.p (sideState r j) r.D ∧
    entropyCurrent r c i (air r j f) = coldCurrent f r.p (sideState r j) r.D := by
  obtain ⟨h,h'⟩ := insulated_current r c i (air r j f) rfl (fun _ => rfl)
  rw [h,h']
  simp only [air_entropy,and_self]
  rfl

theorem liquid_current :
    continuedCurrent r c i (liquid r f c j) = coldCurrent f r.p (sideState r j) r.D ∧
    entropyCurrent r c i (liquid r f c j) = coldCurrent f r.p (sideState r j) r.D := by
  obtain ⟨h,h'⟩ := insulated_current r c i (liquid r f c j) rfl (fun _ => rfl)
  rw [h,h']
  simp only [liquid_entropy,and_self]
  rfl

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.cold_smooth
#print axioms Kasumi.Impact.Atlas.Rim.cold_divergence
#print axioms Kasumi.Impact.Atlas.Rim.cold_normal
#print axioms Kasumi.Impact.Atlas.Rim.cold_front
#print axioms Kasumi.Impact.Atlas.Rim.air_entropy
#print axioms Kasumi.Impact.Atlas.Rim.liquid_entropy
#print axioms Kasumi.Impact.Atlas.Rim.insulated_current
#print axioms Kasumi.Impact.Atlas.Rim.air_current
#print axioms Kasumi.Impact.Atlas.Rim.liquid_current
