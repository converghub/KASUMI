import ImpactDiffuseFrontPerturbation
import ImpactDiffuseFrontLocalization

/-!
A change measured in a band reallocates exactly that amount between shock and reversible work.
Other heating channels, the material trajectory and all distributional right hand sides are
fixed.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Calorimetry Flow

variable {D : Regime} (a b : ℝ) {G : Plane → ℝ}

theorem single_display (h : observable (experiment D) G) :
    display (differential D a b) G = Calorimetry.shock (experiment D) G (sensor D a b).φ := by
  have ht := (balance h (sensor D a a)).2.2.2.2
  change Calorimetry.shock (experiment D) G _ =
    Calorimetry.shock (experiment D) (energy D) _ - ∫ _ in positive, _ ∂_ at ht
  rw [empty_band,Measure.restrict_zero,integral_zero_measure,base_shock] at ht
  simp [display,differential,ht]

def Accounting (D : Regime) (G : Plane → ℝ) :=
  observable (experiment D) G ∧
  CoupledLaw (mesh D) (loads (experiment D) G) univ ∧
  Distribution (mesh D) (loads (experiment D) G) univ ∧
  (∀ i q, rhs (loads (experiment D) G) i q = rhs (loading D) i q) ∧
  ∀ s : Sensor (experiment D),
    (∀ i, 0 ≤ heats (mesh D) (loads (experiment D) G) s.φ i) ∧
    (∀ j : Fin 4, heats (mesh D) (loads (experiment D) G) s.φ j.succ = 0) ∧
    physicalInput (mesh D) s.φ = Flow.work (mesh D) (loads (experiment D) G) s.φ +
      ∑ i, heats (mesh D) (loads (experiment D) G) s.φ i

theorem inactive (D : Regime) (φ : Scalar) (j : Fin 4) :
    heats (mesh D) (loading D) φ j.succ = 0 := by
  have hq : sliding (loading D) = 0 := by
    funext e
    simp [sliding,loading,rates,physical]
  rw [heats,hq,surface_zero,no_component D drag (fun i => (no_sources D i).2.1),
    no_component D fluid (fun i => (no_sources D i).2.2.1),
    no_component D solid (fun i => (no_sources D i).2.2.2)]
  fin_cases j <;> rfl

theorem accounting (h : observable (experiment D) G) : Accounting D G := by
  obtain ⟨hc,hd,hr,_⟩ := governing h.1
  refine ⟨h,hc,hd,hr,fun s => ?_⟩
  obtain ⟨hp,hb,he,_⟩ := balance h s
  exact ⟨hp,fun j => (he j).trans (inactive D _ j),hb⟩

def Split (D : Regime) (a b x : ℝ) (G : Plane → ℝ) :=
  physicalInput (mesh D) (sensor D a b).φ = D.input * (b-a) ∧
  Flow.work (mesh D) (loads (experiment D) G) (sensor D a b).φ = D.work * (b-a) - x ∧
  Calorimetry.shock (experiment D) G (sensor D a b).φ = D.heating * (b-a) + x

theorem reallocation (h : observable (experiment D) G) (ha : a < b) {x : ℝ}
    (hr : display (differential D a b) G = display (differential D a b) (energy D) + x) :
    Split D a b x G := by
  have hp := max_eq_left (sub_pos.mpr ha).le
  rw [single_display a b h,base_display,hp] at hr
  refine ⟨by rw [thermal_input,hp],?_,hr⟩
  obtain ⟨hw,hs⟩ := (balance h (sensor D a b)).2.2.2
  have he : Flow.work (mesh D) (loads (experiment D) G) (sensor D a b).φ +
      Calorimetry.shock (experiment D) G (sensor D a b).φ =
    Flow.work (mesh D) (loading D) (sensor D a b).φ +
      Calorimetry.shock (experiment D) (energy D) (sensor D a b).φ := by
    change Flow.work (experiment D).p _ _ + _ = _
    rw [hw,hs]
    exact add_add_sub_cancel _ _ _
  rw [hr,base_work,base_shock,hp] at he
  linarith only [he]

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.single_display
#print axioms Kasumi.Impact.Atlas.DiffuseFront.inactive
#print axioms Kasumi.Impact.Atlas.DiffuseFront.accounting
#print axioms Kasumi.Impact.Atlas.DiffuseFront.reallocation
