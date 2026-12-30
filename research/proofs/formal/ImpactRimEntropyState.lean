import ImpactRimProbe
import ImpactRailEntropyFailure
import ImpactEntropyLaw

/-! Each of the eight physical regions specifies an equation of state.
The pressure offset distinguishes the two insulated fluids. Resistance
and the solid flag distinguish the two conducting layers. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

variable (r : Rig) (f : Profile) (c : Arc) (b i j : Bool) (m : Flow.State Bool) (x : X)

def entropyEOS : StiffPhase.EOS :=
  if m.resistance 0 false true = 0 then
    if tag m = 0 then Offset.gas (gap c) r.p (gap_pos c).le else Crossing.gas r.p
  else (r.material (m.phase false).solid).g

def thermalLabel := if m.resistance 0 false true = 0 then 1 else Rail.factor i x
def heatCapacity := (entropyEOS r c m).cv / thermalLabel i m x
def specificEntropy := specific (entropyEOS r c m) (m.phase i) x / thermalLabel i m x

theorem air_data :
    entropyEOS r c (air r j f) = Crossing.gas r.p ∧ thermalLabel i (air r j f) x = 1 := by
  have h : (air r j f).resistance 0 false true = 0 := rfl
  simp [entropyEOS,thermalLabel,h,tag_air]

theorem liquid_data :
    entropyEOS r c (liquid r f c j) = Offset.gas (gap c) r.p (gap_pos c).le ∧
    thermalLabel i (liquid r f c j) x = 1 := by
  have h : (liquid r f c j).resistance 0 false true = 0 := rfl
  simp [entropyEOS,thermalLabel,h,tag_liquid]

theorem layer_data :
    entropyEOS r c (layers r b j) = (Rail.phase r b j).g ∧
    thermalLabel i (layers r b j) x = Rail.factor i x := by
  have h : (layers r b j).resistance 0 false true ≠ 0 :=
    (half_pos (Rail.phase r b j).density).ne'
  rw [entropyEOS,if_neg h,thermalLabel,if_neg h]
  cases j <;> exact ⟨rfl,rfl⟩

theorem layer_entropy : specificEntropy r c i (layers r b j) x =
    Rail.entropy (Rail.phase r b j) (Rail.factor i x) := by
  obtain ⟨hg,hl⟩ := layer_data r c b i j x
  rw [specificEntropy,hg,hl,specific,Rail.entropy,mul_comm]
  rfl

def EntropyState : Prop :=
  let B := m.phase i
  let h := thermalLabel i m x
  0 < h ∧ ∃ a : Fluid, entropyEOS r c m = a.g ∧ B.ρ x = a.ρ ∧ B.p x = a.p ∧
    B.e x = internal a ∧ B.θ x = temperature a * h

theorem air_state : EntropyState r c i (air r j f) x := by
  obtain ⟨hg,hl⟩ := air_data r f c i j x
  let s := sideState r j
  let a : Fluid := ⟨Crossing.gas r.p,Crossing.density f s x,s.p,
    Crossing.rho_pos f s x,by simpa [Crossing.gas] using s.pressure⟩
  refine ⟨one_pos.trans_eq hl.symm,a,hg,rfl,rfl,?_,?_⟩
  · change Crossing.temp f r.p s x = internal a
    simp [a,internal,Fluid.P,Crossing.gas,Crossing.temp,div_div]
  change Crossing.temp f r.p s x = temperature a * _
  rw [hl]
  simp [a,temperature,Fluid.P,Crossing.gas,Crossing.temp]

theorem liquid_state : EntropyState r c i (liquid r f c j) x := by
  obtain ⟨hg,hl⟩ := liquid_data r f c i j x
  let s := sideState r j
  let a : Fluid := ⟨Offset.gas (gap c) r.p (gap_pos c).le,Crossing.density f s x,
    s.p-gap c,Crossing.rho_pos f s x,by simpa [Offset.gas] using s.pressure⟩
  refine ⟨one_pos.trans_eq hl.symm,a,hg,rfl,rfl,?_,?_⟩
  · change Crossing.temp f r.p s x + gap c / Crossing.density f s x = internal a
    simp [a,internal,Fluid.P,Offset.gas,Crossing.temp,add_div,div_div]
  change Crossing.temp f r.p s x = temperature a * _
  rw [hl]
  simp [a,temperature,Fluid.P,Offset.gas,Crossing.temp]

theorem layer_state (hy : x 2 < 2) : EntropyState r c i (layers r b j) x := by
  obtain ⟨hg,hl⟩ := layer_data r c b i j x
  exact ⟨(Rail.factor_pos i x hy).trans_eq hl.symm,Rail.phase r b j,hg,rfl,rfl,rfl,
    congrArg (temperature (Rail.phase r b j) * ·) hl.symm⟩

theorem entropy_states (hy : x 2 < 2) :
    Every (fun a => EntropyState r c i a x) (mesh r f c) :=
  extend r f c (Rail.regions r f (fun l => air_state r f c i l x)
    (fun k l => layer_state r c k i l x hy)) (fun l => liquid_state r f c i l x)

theorem entropy_caloric (h : EntropyState r c i m x) :
    let B := m.phase i
    let E := Rail.thermalEOS (entropyEOS r c m) h.1
    let s := specificEntropy r c i m x
    0 < heatCapacity r c i m x ∧ 0 < B.θ x ∧ 0 < B.ρ x ∧
    B.e x = E.U (B.ρ x)⁻¹ s ∧ HasDerivAt (E.U (B.ρ x)⁻¹) (B.θ x) s ∧
    HasDerivAt (fun v => E.U v s) (-B.p x) (B.ρ x)⁻¹ := by
  obtain ⟨a,hg,hr,hp,he,ht⟩ := h.2
  have hs : specificEntropy r c i m x = Rail.entropy a (thermalLabel i m x) := by
    rw [specificEntropy,specific,hg,hp,hr,Rail.entropy,mul_comm]
    rfl
  dsimp only
  simp only [heatCapacity,hg,ht,hr,hp,he,hs]
  exact ⟨div_pos a.g.capacity h.1,mul_pos (temperature_pos a) h.1,a.density,
    (Rail.energy a h.1).symm,Rail.caloric_derivative a h.1,Rail.pressure_derivative a h.1⟩

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.air_data
#print axioms Kasumi.Impact.Atlas.Rim.liquid_data
#print axioms Kasumi.Impact.Atlas.Rim.layer_data
#print axioms Kasumi.Impact.Atlas.Rim.layer_entropy
#print axioms Kasumi.Impact.Atlas.Rim.air_state
#print axioms Kasumi.Impact.Atlas.Rim.liquid_state
#print axioms Kasumi.Impact.Atlas.Rim.layer_state
#print axioms Kasumi.Impact.Atlas.Rim.entropy_states
#print axioms Kasumi.Impact.Atlas.Rim.entropy_caloric
