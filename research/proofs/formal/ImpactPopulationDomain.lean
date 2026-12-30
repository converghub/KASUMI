import ImpactPopulationProtocol
import ImpactAtlasControl

/-! Smooth probes and finite moving volumes share one observable current. The volume test charges the two time slices and the true exterior flux. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

open Control

structure Region (E : Experiment I) where
  walls : List Wall
  a : ℝ
  b : ℝ
  ordered : a < b
  bounded : IsCompact (closure (cell (slab a b walls)))
  scope : cell (slab a b walls) ⊆ E.A

variable (V : Region E)

def slabSensor : Sensor E :=
  ⟨unit (slab V.a V.b V.walls),unit_nice _,unit_compact V.bounded,
    unit_support.trans V.scope,unit_nonneg _⟩

def shut (E : Experiment I) : Sensor E :=
  ⟨0,nice continuous_zero,HasCompactSupport.zero,by simp,le_rfl⟩

def positiveGauge (s : Sensor E) : Gauge E := fun b => if b then s else shut E

def capture := positiveGauge (slabSensor V)

theorem actual (s : Sensor E) (G : Plane → ℝ) :
    display (positiveGauge s) G = shock E G s.φ := by
  change shock E G s.φ - surface E.p (front (loads E G)) 0 = _
  rw [surface_empty,sub_zero]

theorem smooth_input (s : Sensor E) (ht : Test s.φ) :
    physicalInput E.p s.φ = observed E.p s.φ := by
  rw [physicalInput,account_congr (data_heat E.coupled) s.scope]
  have he := heat_balance E.smooth E.coupled ht s.scope
  rw [observed]
  exact eq_neg_of_add_eq_zero_right he

def faceInput :=
  slice E.p current V.walls (upper 0 V.b) - slice E.p current V.walls (lower 0 V.a) +
    exterior E.p current V.walls V.a V.b

theorem moving_input : physicalInput E.p (slabSensor V).φ = faceInput V :=
  (exact_flux (smooth_heat E.smooth) V.bounded).symm.trans (faces_of_slab _ _ V.ordered _)

def book (G : Plane → ℝ) :=
  ledger E.p (loads E G) V.walls V.a V.b

theorem book_front (G : Plane → ℝ) : (book V G).front = display (capture V) G :=
  (actual (slabSensor V) G).symm

theorem closed_book (hg : observable E G) : Balance.Closed (book V G) := by
  obtain ⟨hp,he,_⟩ := balance hg (slabSensor V)
  rw [moving_input,Fin.sum_univ_five] at he
  exact ⟨sub_eq_iff_eq_add'.mpr he,hp 0,hp 1,hp 2,hp 3,hp 4⟩

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.actual
#print axioms Kasumi.Impact.Atlas.Calorimetry.smooth_input
#print axioms Kasumi.Impact.Atlas.Calorimetry.moving_input
#print axioms Kasumi.Impact.Atlas.Calorimetry.book_front
#print axioms Kasumi.Impact.Atlas.Calorimetry.closed_book
