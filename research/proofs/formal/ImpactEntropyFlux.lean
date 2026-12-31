import ImpactEntropyField

/-! Individual material currents and the four shock contributions.
The artificial split of the reflected gas wave at the liquid arrival
time is removed by additivity of its space-time trace integral. -/
noncomputable section
namespace Kasumi.Impact
open Coupled Wedge MeasureTheory

theorem span_add {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c) (l : Line) {φ : Scalar}
    (hp : Continuous φ) : span a c l φ = span a b l φ + span b c l φ := by
  have e : footprint a c = footprint a b ∪ footprint b c := by
    ext y
    simp only [Set.mem_union,footprint_iff,Set.mem_Icc]
    constructor
    · intro h
      rcases le_total (y 0) b with k|k
      · exact Or.inl ⟨⟨h.1.1,k⟩,h.2⟩
      exact Or.inr ⟨⟨k,h.1.2⟩,h.2⟩
    rintro (h|h)
    · exact ⟨⟨h.1.1,h.1.2.trans hb⟩,h.2⟩
    exact ⟨⟨ha.trans h.1.1,h.1.2⟩,h.2⟩
  have h : ∀ᵐ y : Vec ∂volume, y 0 ≠ b :=
    Measure.ae_eval_ne (fun _ : Axis => (volume : Measure ℝ)) 0 b
  have eq : footprint b c \ footprint a b =ᵐ[volume] footprint b c := by
    filter_upwards [h] with y hy
    refine propext ⟨fun h => h.1,fun h => ⟨h,fun k => hy ?_⟩⟩
    exact le_antisymm ((footprint_iff _).mp k).1.2 ((footprint_iff _).mp h).1.1
  have hi (x y : ℝ) : IntegrableOn (fun z => φ (location l z)) (footprint x y) volume :=
    (hp.comp (location_cont l)).integrableOn_Icc
  have hm (x y : ℝ) : MeasurableSet (footprint x y) := measurableSet_Icc
  unfold span
  rw [e,←Set.union_diff_self,setIntegral_union Set.disjoint_sdiff_right
    ((hm b c).diff (hm a b)) (hi a b) ((hi b c).mono_set Set.diff_subset),
    setIntegral_congr_set eq]

namespace Window

variable {S : Stack} (w : Window S) (s : ℝ) (m : Matter)

def phaseMass : Current := fun k z =>
  if S.material z = m then mass (w.field z) k z else 0

def specificEntropy : Scalar := fun z => S.response id id s (w.field z) z

def phaseEntropy : Current := fun k z => w.specificEntropy s z * w.phaseMass m k z

def entropyFlux : Current := fun k z => w.specificEntropy s z * mass (w.field z) k z

def gasProduction (φ : Scalar) :=
  span w.start 0 (path 0 0 S.gas.s) φ * S.gas.a.production S.gas.d +
  span 0 w.finish (path 0 0 (S.gas.tip S.liquid.load)) φ * S.gas.reflectEntropy S.liquid.load

def liquidProduction (φ : Scalar) :=
  span 0 S.arrive (path 0 0 S.water.s) φ * S.liquid.production S.water.d +
  span S.arrive w.finish (path S.depth S.arrive (S.water.tip S.load)) φ *
    S.water.reflectEntropy S.load

def phaseProduction (φ : Scalar) : ℝ :=
  match m with
  | .gas => w.gasProduction φ
  | .liquid => w.liquidProduction φ
  | .solid => 0

theorem entropy_eos (z : X) :
    w.specificEntropy s z =
      match S.material z with
      | .gas => S.gas.a.g.cv * (Real.log ((w.field z).p z + S.gas.a.g.pInf) -
          S.gas.a.g.γ * Real.log ((w.field z).ρ z))
      | .liquid => S.liquid.g.cv * (Real.log ((w.field z).p z + S.liquid.g.pInf) -
          S.liquid.g.γ * Real.log ((w.field z).ρ z))
      | .solid => s := by
  unfold specificEntropy Stack.response
  cases S.material z <;> rfl

theorem phaseMass_eq :
    w.phaseMass m = w.transport (fun _ => if Matter.gas = m then 1 else 0)
      (fun _ => if Matter.liquid = m then 1 else 0) (if Matter.solid = m then 1 else 0) := by
  funext k z
  unfold phaseMass transport Stack.response
  cases S.material z <;> split <;> simp

theorem phaseEntropy_eq :
    w.phaseEntropy s m = w.transport (if Matter.gas = m then id else fun _ => 0)
      (if Matter.liquid = m then id else fun _ => 0) (if Matter.solid = m then s else 0) := by
  funext k z
  unfold phaseEntropy phaseMass specificEntropy transport Stack.response
  cases S.material z <;> cases m <;> simp

theorem mass_sum (k : Slot) (z : X) :
    w.phaseMass .gas k z + w.phaseMass .liquid k z + w.phaseMass .solid k z =
      w.flux .density k z := by
  unfold phaseMass
  cases S.material z <;> simp [flux,Channel.flow]

theorem entropy_sum (k : Slot) (z : X) :
    w.phaseEntropy s .gas k z + w.phaseEntropy s .liquid k z + w.phaseEntropy s .solid k z =
      w.entropyFlux s k z := by
  rw [phaseEntropy,phaseEntropy,phaseEntropy,←mul_add,←mul_add,w.mass_sum]
  rfl

theorem gas_const (φ : Scalar) (v : ℝ) : w.gasDefect (fun _ => v) φ = 0 := by
  simp only [gasDefect,Entropy.incidentSource,Entropy.gasSource,Incident.incidentRate,
    Incident.reflectedRate,sub_self,mul_zero,add_zero]

theorem liquid_const (φ : Scalar) (v : ℝ) : w.liquidDefect (fun _ => v) φ = 0 := by
  simp only [liquidDefect,Entropy.transmittedSource,Entropy.liquidSource,Incident.incidentRate,
    Incident.reflectedRate,sub_self,mul_zero,add_zero]

theorem gas_identity {φ : Scalar} (hp : Continuous φ) :
    w.gasDefect id φ = w.gasProduction φ := by
  rw [gasDefect,Entropy.incidentSource,Entropy.gasSource,Entropy.gasSource,
    Incident.identity_incident,Incident.identity_reflected,gasProduction,
    span_add S.time_pos.le w.late.le _ hp,add_mul]

theorem liquid_identity (φ : Scalar) : w.liquidDefect id φ = w.liquidProduction φ := by
  rw [liquidDefect,Entropy.transmittedSource,Entropy.liquidSource,Incident.identity_incident,
    Incident.identity_reflected]
  rfl

theorem phase_identity {φ : Scalar} (hp : Continuous φ) :
    w.gasDefect (if Matter.gas = m then id else fun _ => 0) φ +
      w.liquidDefect (if Matter.liquid = m then id else fun _ => 0) φ =
      w.phaseProduction m φ := by
  cases m <;> simp [phaseProduction,w.gas_identity hp,w.liquid_identity,w.gas_const,w.liquid_const]

end Window
end Kasumi.Impact
#print axioms Kasumi.Impact.span_add
#print axioms Kasumi.Impact.Window.entropy_eos
#print axioms Kasumi.Impact.Window.phaseMass_eq
#print axioms Kasumi.Impact.Window.phaseEntropy_eq
#print axioms Kasumi.Impact.Window.mass_sum
#print axioms Kasumi.Impact.Window.entropy_sum
#print axioms Kasumi.Impact.Window.gas_const
#print axioms Kasumi.Impact.Window.liquid_const
#print axioms Kasumi.Impact.Window.gas_identity
#print axioms Kasumi.Impact.Window.liquid_identity
#print axioms Kasumi.Impact.Window.phase_identity
