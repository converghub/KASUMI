import ImpactDiffuseFrontShearAmbiguity
import ImpactDiffuseFrontShearPotentialVorticity

/-!
A constant change of the energy on a mixed trace induces opposite offsets in work and heat.
The identities concern the actual interface rates and compact calorimetric windows on the
sheared solution.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Calorimetry Flow

variable (D : Regime) (P : Waves) (G : Plane → ℝ) (u : ℝ)

def ConstantShift := ∀ y, (G - energy D) (hiddenState D y) = u

theorem shifted_points (hc : ConstantShift D G u) (y : ℝ) :
    frontWork D G y = D.work + D.m*u ∧ frontHeat D G y = D.heating - D.m*u := by
  rw [frontWork,frontHeat,hc]
  exact ⟨rfl,rfl⟩

theorem shifted_rates (hc : ConstantShift D G u) (e : Face Unit) :
    pressure (loads (DiffuseFront.experiment D) G) e = D.work + D.m*u ∧
    front (loads (DiffuseFront.experiment D) G) e = D.heating - D.m*u := by
  simp only [pressure,front,Fintype.sum_unique,loads,alter,DiffuseFront.experiment,debit,
    DiffuseFront.sites,abs_of_pos D.m_pos,indicator_of_mem (unseen D (point e 2)).1,hc _,
    move,loading,rates,Flow.physical,one_mul,and_self]

theorem shifted_display (hc : ConstantShift D G u) (φ : Scalar) :
    Flow.work (mesh D P) (loads (experiment D P) G) φ =
      surface (DiffuseFront.mesh D) (fun _ => D.work + D.m*u) φ ∧
    Calorimetry.shock (experiment D P) G φ =
      surface (DiffuseFront.mesh D) (fun _ => D.heating - D.m*u) φ := by
  have hw := funext (fun e => (shifted_rates D G u hc e).1)
  have hh := funext (fun e => (shifted_rates D G u hc e).2)
  rw [work_same,heat_same,Flow.work,hw,
    DiffuseFront.no_component D _ (fun j => (DiffuseFront.no_sources D j).1),zero_add]
  refine ⟨rfl,?_⟩
  change surface _ (front (loads _ G)) φ = _
  rw [hh]
  rfl

theorem shifted_window (hc : ConstantShift D G u) (a b : ℝ) (h : a < b) :
    Split D P a b (-(D.m*u*(b-a))) G := by
  obtain ⟨hw,hh⟩ := shifted_display D P G u hc (sensor D P a b).φ
  refine ⟨by rw [thermal_input,max_eq_left (sub_pos.mpr h).le],?_,?_⟩
  · rw [hw]
    change surface _ _ (DiffuseFront.sensor D a b).φ = _
    rw [surface_band,max_eq_left (sub_pos.mpr h).le]
    ring
  rw [hh]
  change surface _ _ (DiffuseFront.sensor D a b).φ = _
  rw [surface_band,max_eq_left (sub_pos.mpr h).le]
  ring

theorem shifted_proxy (hc : ConstantShift D G u) (x : X) (hx : OnPlane D x)
    (ho : incident D P (x 0) ≠ 0) :
    pvEstimate D P x - frontHeat D G (x 2) = D.m*u := by
  rw [baseline_estimate D P x hx ho,(shifted_points D G u hc _).2,sub_sub_cancel]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.shifted_points
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.shifted_rates
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.shifted_display
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.shifted_window
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.shifted_proxy
