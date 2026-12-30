import ImpactDiffuseFrontSweepRank

/-! Adaptive observation of a thermally stratified elastic shock. For every prescribed
supersonic incident Mach number and every nonnegative laboratory Mach number there is
a certified weak solution. One and the same material is used across the full family.
All quantities below concern the one-solid planar model. -/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Calorimetry
open Observation (vary)

theorem all_mach (w : Medium) (M L : ℝ) (h : 1 < M) (hl : 0 ≤ L) :
    let D := setup w M L h
    speedRatio D false = M ∧ laboratory D = L ∧
    Universal w (energy D) ∧
    (∀ φ, NoAtoms (recorded (experiment D) φ)) ∧
    (∀ a b, a < b →
      recorded (experiment D) (sensor D a b).φ univ = ENNReal.ofReal (3*w.c*M*(b-a)) ∧
      physicalInput (mesh D) (sensor D a b).φ = D.input * (b-a)) ∧
    (∀ P : Protocol (experiment D), ∀ a b, a < b → windows P = [] →
      Family P univ a b) ∧
    (∀ Q : Sweep, ∀ a b, a < b →
      (completeBand D Q a b ↔ D.r⁻¹ ∈ slices Q (energy D))) := by
  intro D
  obtain ⟨hm,hb⟩ := calibration w M L h hl
  refine ⟨hm,hb,baseline D,atomless D,fun a b hab => ?_,fun P a b => point_survey P a b,
    fun Q a b => band_iff D Q a b⟩
  rw [weight,Regime.mass,thermal_input,max_eq_left (sub_pos.mpr hab).le]
  exact ⟨rfl,rfl⟩

theorem mixed_protocol {D : Regime} (P : Protocol (experiment D))
    (y ε : ℝ) (hε : 0 < ε) {V : Set Plane} (hv : IsOpen V) (hy : hiddenState D y ∈ V) :
    ∃ a b : ℝ, y < a ∧ a < b ∧ b < y+ε ∧
      ∃ (H : Plane → ℝ) (d : ℝ), Observation.Probe V H ∧ 0 < d ∧
        ∀ x : ℝ, |x| < d →
          let G := vary (energy D) H x
          Universal D.toMedium G ∧ logbook P G = logbook P (energy D) ∧
          (∀ p ∉ V, G =ᶠ[𝓝 p] energy D) ∧ Split D a b x G := by
  obtain ⟨a,b,ha,hab,hb,_,H,d,hH,hd,hh⟩ := every_neighborhood P hv y ε hy hε
  refine ⟨a,b,ha,hab,hb,H,d,hH,hd,fun x hx => ?_⟩
  obtain ⟨hg,hv',hl,hs⟩ := hh x hx
  exact ⟨universal D hg.1.1,hl,hv',hs⟩

def specimen := setup ⟨1,1,one_pos,one_pos⟩ (5/3) 0 (by norm_num)

theorem unit_window :
    let D := specimen
    Certified D (energy D) ∧ laboratory D = 0 ∧ speedRatio D false = 5/3 ∧
    recorded (experiment D) (sensor D 0 1).φ univ = 5 ∧
    physicalInput (mesh D) (sensor D 0 1).φ = 25 ∧
    Flow.work (mesh D) (loading D) (sensor D 0 1).φ = 20 ∧
    Calorimetry.shock (experiment D) (energy D) (sensor D 0 1).φ = 5 := by
  intro D
  have hc := calibration ⟨1,1,one_pos,one_pos⟩ (5/3) 0 (by norm_num) le_rfl
  refine ⟨base_certificate D,hc.2,hc.1,?_⟩
  rw [weight,thermal_input,base_work,base_shock]
  norm_num [D,specimen,setup,Regime.input,Regime.work,Regime.heating,Regime.gain,
    Regime.A,Regime.k,Regime.m,Regime.r]

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.all_mach
#print axioms Kasumi.Impact.Atlas.DiffuseFront.mixed_protocol
#print axioms Kasumi.Impact.Atlas.DiffuseFront.unit_window
