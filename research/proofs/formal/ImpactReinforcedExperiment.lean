import ImpactReinforcedHistory
import ImpactReinforcedTwinState
import ImpactReinforcedMach

/-! Full data from a family of rigs with the same drive and upstream
solid. Geometry, pressure jump, vorticity profile and observer may vary.
The observation bank also contains actual entropy fluxes. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig phase angle stretchJ tilt thermalEOS factor entropy)
open Crossing (Profile)
open Interface.Germ (Agrees)
open Control

def Family (r q : Rig) := q.d = r.d ∧ q.material true = r.material true

theorem family_self (r : Rig) : Family r r := ⟨rfl,rfl⟩

def experiment (r : Rig) (f : Profile) (c : Rim.Arc) (S : Material) :=
  mesh S (Rim.mesh r f c)

abbrev Record := Measurements Bool × (Bool → Current)

def readings (r : Rig) (f : Profile) (c : Rim.Arc) (S : Material) : Record :=
  (measure (experiment r f c S) (Rim.loads r f c),
    fun i => readout (experiment r f c S) (Rim.entropyCurrent r c i))

def observedData (r : Rig) (f : Profile) (c : Rim.Arc) : Record :=
  (measure (Rim.mesh r f c) (Rim.loads r f c),Rim.entropyFlux r f c)

abbrev Bank (r : Rig) := {q // Family r q} → Profile → Rim.Arc → Record

def bank (r : Rig) (S : Material) : Bank r := fun q f c => readings q.1 f c S

variable {r q : Rig} {w : ℝ} {S : Material}

theorem same_family (h : Twin r w S) (hq : Family r q) : Twin q w S := by
  refine ⟨h.physical,?_,?_,?_⟩
  · simpa only [weight,hq.1,hq.2] using h.lower
  · simpa only [baseline,weight,material,hq.1,hq.2] using h.first
  simpa only [radius,material,hq.1] using h.germ

theorem all_readings (h : Twin r w S) (f : Profile) (c : Rim.Arc) :
    readings r f c S = observedData r f c :=
  Prod.ext (measure_eq (twin_rim h f c) (rim_loads r f c _))
    (funext fun i => readout_eq (C := Rim.entropyCurrent r c i) (C' := Rim.entropyCurrent r c i)
      (twin_rim h f c) (fun _ _ => rfl))

theorem bank_eq (h : Twin r w S) : bank r S = bank r (baseline r) := by
  funext q f c
  exact (all_readings (same_family h q.2) f c).trans
    (all_readings (same_family (base_twin r) q.2) f c).symm

variable (f : Profile) (c : Rim.Arc)

theorem experiment_solid (r : Rig) (S : Material) (x : X) (i : Bool) :
    ((select (experiment r f c S) x).phase i).solid = true ↔ 1 < x 2 := by
  rw [experiment,select_mesh]
  have h := rim_solid r f c (weight r) x i
  rw [rim,select_mesh] at h
  exact h

theorem experiment_select (r : Rig) (S : Material) (x : X) (hx : 1 < x 2) (i : Bool) :
    (select (experiment r f c S) x).phase i = twinBody r S (sideIndex r x) i := by
  rw [experiment,select_mesh]
  simp only [Rim.mesh,Rim.stack,Rail.top,select,Rail.plane_level,sub_nonpos,
    if_neg hx.not_le,if_neg (zero_lt_one.trans hx).not_le,sideIndex]
  split <;> rfl

def Robust (r : Rig) (w : ℝ) (S : Material) :=
  ∀ x ∈ Rim.domain r c, ∀ i, ((select (experiment r f c S) x).phase i).solid = true →
    let b := (select (experiment r f c S) x).phase i
    let z := phase r true (sideIndex r x)
    let s := entropy z (factor i x)
    b.W = S.W ∧ b.P = S.P ∧ b.ρ x * jac (b.F x) = r.o.ρ ∧
    stiffness b x = 2*w*r.d.k ∧
    ∀ (hx : x 2 < 2) (u : Interface.Caloric),
      Agrees (thermalEOS z.g (Rail.factor_pos i x hx)) u (Interface.volume b x) s →
      Elliptic b x r.o.ρ u s (mixedMargin r)

theorem robust (h : Twin r w S) : Robust f c r w S := by
  intro x hx i hi
  have hy := (experiment_solid f c r S x i).mp hi
  rw [experiment_select f c r S x hy]
  refine ⟨rfl,rfl,?_,twin_stiffness h hx.1 hy.le _ _,fun _ _ hu => twin_elliptic h hx.1 hy.le _ _ hu⟩
  change (phase r true (sideIndex r x)).ρ *
    jac (tilt (stretchJ r (sideIndex r x)) (angle r.d x)) = _
  rw [Rail.tilt_jac,Rail.phase_density,Rail.phase_mass]

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.family_self
#print axioms Kasumi.Impact.Atlas.Reinforced.same_family
#print axioms Kasumi.Impact.Atlas.Reinforced.all_readings
#print axioms Kasumi.Impact.Atlas.Reinforced.bank_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.experiment_solid
#print axioms Kasumi.Impact.Atlas.Reinforced.experiment_select
#print axioms Kasumi.Impact.Atlas.Reinforced.robust
