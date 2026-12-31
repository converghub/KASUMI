import ImpactPopulationProtocol

/-! A finite matrix built only from the realised transcript. Column entries are signed weight coefficients for physical populations. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

variable (P : Protocol E) (s : Gauge E)

abbrev Index (P : Protocol E) := Fin (windows P).length
abbrev Row (P : Protocol E) := Option (Index P)
abbrev Column (P : Protocol E) := Row P × Bool

def selectGauge (j : Row P) : Gauge E :=
  match j with
  | none => s
  | some i => (windows P).get i

def panel (i : Column P) : Measure Plane :=
  recorded E (selectGauge P s i.1 i.2).φ

def contrast (j : Row P) : Column P → ℝ :=
  Pi.single (j,true) 1 - Pi.single (j,false) 1

def matrix (i : Index P) := contrast P (some i)

def coverage := E.S ∪ {x | x ∈ probes P}

def solvable :=
  Recovered (panel P s) (contrast P none) (matrix P)
    (Observation.hidden positive (coverage P))

theorem panel_finite (i : Column P) : IsFiniteMeasure (panel P s i) :=
  finite_sensor _

theorem response_formula (h : observable E G) (j : Row P) :
    display (selectGauge P s j) G = display (selectGauge P s j) E.F -
    contrast P j ⬝ᵥ Observation.change (panel P s) positive (G-E.F) := by
  rw [contrast,sub_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul,
    display,display,(balance h (selectGauge P s j true)).2.2.2.2,
    (balance h (selectGauge P s j false)).2.2.2.2]
  simp only [Observation.change,moment,panel]
  ring

theorem data_equiv (h : observable E G) :
    logbook P G = logbook P E.F ↔
      (∀ i, matrix P i ⬝ᵥ Observation.change (panel P s) positive (G-E.F) = 0) ∧
      ∀ x ∈ coverage P, G =ᶠ[𝓝 x] E.F := by
  rw [replies_match]
  have he (i : Index P) :
      display ((windows P).get i) G = display ((windows P).get i) E.F ↔
      matrix P i ⬝ᵥ Observation.change (panel P s) positive (G-E.F) = 0 := by
    change display (selectGauge P s (some i)) G = _ ↔ _
    rw [response_formula P s h]
    exact sub_eq_self
  refine ⟨fun h' => ⟨fun i => (he i).mp (h'.1 _ (List.get_mem _ _)),
    fun x hx => hx.elim (h.1.traces _) (h'.2 _)⟩,fun h' => ⟨?_,fun x hx => h'.2 x (.inr hx)⟩⟩
  intro u hu
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hu
  exact (he j).mpr (h'.1 j)

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.panel_finite
#print axioms Kasumi.Impact.Atlas.Calorimetry.response_formula
#print axioms Kasumi.Impact.Atlas.Calorimetry.data_equiv
