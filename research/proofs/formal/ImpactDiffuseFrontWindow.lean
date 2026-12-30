import ImpactDiffuseFrontPopulation

/-!
A physical detector with unit observation time, unit depth, and arbitrary lateral interval.
Its projected shock mass is the mass flux times the interval width.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Calorimetry

variable (D : Regime) (a b : ℝ)

def cell : Set X := Icc ![0,-(|D.speed|+1),a,0] ![1,|D.speed|+1,b,1]
def band : Set Vec := Icc ![0,a,0] ![1,b,1]

def sensor : Sensor (experiment D) where
  φ := (cell D a b).indicator (fun _ => 1)
  nice := (nice continuous_const).restrict measurableSet_Icc
  finite := HasCompactSupport.intro isCompact_Icc (fun _ h => indicator_of_not_mem h _)
  scope := subset_univ _
  pos := indicator_nonneg (fun _ _ => zero_le_one)

def differential : Gauge (experiment D) := fun c =>
  if c then sensor D a b else sensor D a a

theorem crossing (y : Vec) :
    face (Curved.shock D.speed) y ∈ cell D a b ↔ y ∈ band a b := by
  rw [Curved.shock_face]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro k
      fin_cases k
      · exact h.1 0
      · exact h.1 2
      exact h.1 3
    intro k
    fin_cases k
    · exact h.2 0
    · exact h.2 2
    exact h.2 3
  intro h
  have hv : |D.speed * y 0| ≤ |D.speed|+1 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ y 0 from h.1 0)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (show y 0 ≤ 1 from h.2 0)).trans
      (le_add_of_nonneg_right zero_le_one)
  refine ⟨?_,?_⟩
  · intro k
    fin_cases k
    · exact h.1 0
    · exact (abs_le.mp hv).1
    · exact h.1 1
    exact h.1 2
  intro k
  fin_cases k
  · exact h.2 0
  · exact (abs_le.mp hv).2
  · exact h.2 1
  exact h.2 2

theorem window_trace (y : Vec) :
    (sensor D a b).φ (face (Curved.shock D.speed) y) = (band a b).indicator (fun _ => 1) y := by
  by_cases h : y ∈ band a b
  · simp [sensor,h,(crossing D a b y).mpr h]
  simp [sensor,h,mt (crossing D a b y).mp h]

theorem projected_band : recorded (experiment D) (sensor D a b).φ =
    ENNReal.ofReal D.m • (volume.restrict (band a b)).map (projection D) := by
  rw [transport_formula,Calorimetry.transport]
  have h : (fun y => ENNReal.ofReal (D.m * (sensor D a b).φ (face (Curved.shock D.speed) y))) =
      (band a b).indicator (fun _ => ENNReal.ofReal D.m) := by
    funext y
    by_cases h : y ∈ band a b <;> simp [window_trace,h]
  rw [h,withDensity_indicator (show MeasurableSet (band a b) from measurableSet_Icc),
    withDensity_const,Measure.map_smul]

theorem volume_band : volume (band a b) = ENNReal.ofReal (b-a) := by
  rw [band,Real.volume_Icc_pi,Fin.prod_univ_three]
  have h (i j k : ℝ) : ![i,j,k] (2:Axis) = k := rfl
  simp [h]

theorem weight : recorded (experiment D) (sensor D a b).φ univ = ENNReal.ofReal (D.m * (b-a)) := by
  rw [projected_band,Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_mul D.m_pos.le,
    Measure.map_apply (projected D).measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,volume_band]

theorem present (h : a < b) : recorded (experiment D) (sensor D a b).φ ≠ 0 := by
  intro he
  have hp := weight D a b
  rw [he] at hp
  exact (ENNReal.ofReal_pos.mpr (mul_pos D.m_pos (sub_pos.mpr h))).ne hp

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.crossing
#print axioms Kasumi.Impact.Atlas.DiffuseFront.window_trace
#print axioms Kasumi.Impact.Atlas.DiffuseFront.projected_band
#print axioms Kasumi.Impact.Atlas.DiffuseFront.volume_band
#print axioms Kasumi.Impact.Atlas.DiffuseFront.weight
#print axioms Kasumi.Impact.Atlas.DiffuseFront.present
