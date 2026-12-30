import ImpactResolvedWitness

/-! A unit area over a unit time interval, cut by the stationary front.
The missing thermal calibration moves exactly one quarter from pressure
work to shock heat in the integral ledger. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Resolved
open Coupled Flow Control MeasureTheory Set
open StiffPhase (EOS)

def sampleWalls := box (axialVector (-1)) (fun _ => 1) []
def sampleCell := cell (slab 0 1 sampleWalls)
def sampleWeight := unit (slab 0 1 sampleWalls)
def sampleCube : Set Vec := Set.pi univ (fun _ => Ioo 0 1)

theorem sample_compact : IsCompact (closure sampleCell) :=
  box_bounded 0 1 (axialVector (-1)) (fun _ => 1) []

theorem sample_cut (y : Vec) : face wall y ∈ sampleCell ↔ y ∈ sampleCube := by
  have h₀ : face wall y 0 = y 0 := ins_other 1 0 y 0
  have h₁ : face wall y 1 = 0 := ins_self 1 0 y
  have h₂ : face wall y 2 = y 1 := ins_other 1 0 y 1
  have h₃ : face wall y 3 = y 2 := ins_other 1 0 y 2
  simp only [sampleCell,sampleWalls,box,slab,cell,mem_inter_iff,after_eq,before_eq,
    mem_setOf,mem_univ,and_true,h₀,h₁,h₂,h₃]
  simp +decide [axialVector,sampleCube,Set.mem_pi,Fin.forall_fin_succ,and_assoc]

theorem sample_area (q : ℝ) : area wall (fun _ => q) sampleWeight = q := by
  have hm : MeasurableSet sampleCube := by
    rw [show sampleCube = face wall ⁻¹' sampleCell from
      Set.ext fun y => (sample_cut y).symm]
    exact ((cell_open _).measurableSet.preimage (face_cont wall).measurable)
  have ht : (fun y => q * sampleWeight (face wall y)) = sampleCube.indicator (fun _ => q) := by
    funext y
    change q * sampleCell.indicator (fun _ => 1) (face wall y) = _
    by_cases h : y ∈ sampleCube <;> simp [Set.indicator,sample_cut,h]
  rw [area,ht,integral_indicator hm,setIntegral_const]
  simp [Measure.real,sampleCube,volume_pi_pi,Real.volume_Ioo]

theorem sample_surface (q : ℝ) : surface sampleMesh (fun _ => q) sampleWeight = q := by
  rw [sampleMesh,surface_split,surface_leaf,surface_leaf,zero_add,zero_add]
  exact sample_area q

theorem sample_compression : component sampleMesh compression sampleWeight = 0 := by
  have hl : compression (single ahead) = 0 := single_zero.1
  have hr : compression (single behind) = 0 := single_zero.1
  have hb : bulk sampleMesh compression = 0 := by
    funext x
    rw [bulk,sampleMesh,select]
    split <;> simp only [select,hl,hr,Pi.zero_apply]
  rw [component,hb]
  simp [volumeTerm]

def report (g : EOS) := ledger sampleMesh (sampleLoads g) sampleWalls 0 1

theorem report_entries (g : EOS) :
    (report g).front = (pairRates g).shock ∧ (report g).work = (pairRates g).work := by
  change surface sampleMesh (front (sampleLoads g)) sampleWeight = _ ∧
    component sampleMesh compression sampleWeight +
      surface sampleMesh (pressure (sampleLoads g)) sampleWeight = _
  have hf : front (sampleLoads g) = fun _ => (pairRates g).shock := by
    funext e
    simp [front,sampleLoads]
  have hw : pressure (sampleLoads g) = fun _ => (pairRates g).work := by
    funext e
    simp [pressure,sampleLoads]
  rw [hf,hw,sample_compression,zero_add,sample_surface,sample_surface]
  exact ⟨rfl,rfl⟩

theorem report_closed {g : EOS} (h : SameEnergy g) : Balance.Closed (report g) :=
  closed zero_lt_one sample_compact sample_smooth (sample_system h _) (sample_regular g)

theorem missing_calibration :
    CoupledLaw sampleMesh (sampleLoads cubic) sampleCell ∧
    CoupledLaw sampleMesh (sampleLoads quadratic) sampleCell ∧
    (∀ i q φ, account (source i q) (rhs (sampleLoads cubic) i q) sampleMesh φ =
      account (source i q) (rhs (sampleLoads quadratic) i q) sampleMesh φ) ∧
    Balance.Closed (report cubic) ∧ Balance.Closed (report quadratic) ∧
    (report cubic).front = 5/8 ∧ (report quadratic).front = 3/8 ∧
    (report cubic).work = 15/8 ∧ (report quadratic).work = 17/8 := by
  refine ⟨sample_system cubic_energy _,sample_system quadratic_energy _,
    sample_sources cubic_energy quadratic_energy,report_closed cubic_energy,
    report_closed quadratic_energy,?_⟩
  rw [(report_entries cubic).1,(report_entries quadratic).1,
    (report_entries cubic).2,(report_entries quadratic).2]
  exact pair_ambiguity

end Kasumi.Impact.Atlas.Resolved
#print axioms Kasumi.Impact.Atlas.Resolved.sample_compact
#print axioms Kasumi.Impact.Atlas.Resolved.sample_cut
#print axioms Kasumi.Impact.Atlas.Resolved.sample_area
#print axioms Kasumi.Impact.Atlas.Resolved.sample_surface
#print axioms Kasumi.Impact.Atlas.Resolved.sample_compression
#print axioms Kasumi.Impact.Atlas.Resolved.report_entries
#print axioms Kasumi.Impact.Atlas.Resolved.report_closed
#print axioms Kasumi.Impact.Atlas.Resolved.missing_calibration
