import ImpactDiffuseFrontShearUniform

/-!
All positive-order derivatives of the two thermodynamic potentials agree on an open
neighborhood of every mixed state in the target range. This retains the whole local pressure
and temperature laws while allowing the energy level at the mixed state to change.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

variable {D : Regime} {G : Plane → ℝ} {u : ℝ}

theorem level_shift (h : GermShift D G u) : ConstantShift D G u := by
  intro y
  rw [Pi.sub_apply,(h y).eq_of_nhds,add_sub_cancel_left]

theorem positive_derivatives {p : Plane}
    (h : G =ᶠ[𝓝 p] (fun q => energy D q + u)) (n : ℕ) :
    iteratedFDeriv ℝ (n+1) G =ᶠ[𝓝 p] iteratedFDeriv ℝ (n+1) (energy D) := by
  induction n with
  | zero =>
    filter_upwards [h.fderiv (𝕜:=ℝ)] with q hq
    ext v
    rw [iteratedFDeriv_one_apply,iteratedFDeriv_one_apply,hq,fderiv_add_const]
  | succ n ih =>
    rw [iteratedFDeriv_succ_eq_comp_left (f:=G),iteratedFDeriv_succ_eq_comp_left (f:=energy D)]
    filter_upwards [ih.fderiv (𝕜:=ℝ)] with q hq
    rw [Function.comp_apply,Function.comp_apply,hq]

theorem all_orders (h : GermShift D G u) (y : ℝ) :
    ∀ᶠ p in 𝓝 (hiddenState D y), G p = energy D p + u ∧
      ∀ n : ℕ, iteratedFDeriv ℝ (n+1) G p = iteratedFDeriv ℝ (n+1) (energy D) p := by
  filter_upwards [eventually_eventually_nhds.mpr (h y)] with p hp
  exact ⟨hp.self_of_nhds,fun n => (positive_derivatives hp n).eq_of_nhds⟩

def DerivativeData (D : Regime) (G : Plane → ℝ) :=
  ∀ y, ∀ᶠ p in 𝓝 (hiddenState D y), ∀ n : ℕ,
    iteratedFDeriv ℝ (n+1) G p = iteratedFDeriv ℝ (n+1) (energy D) p

theorem all_derivatives (h : GermShift D G u) : DerivativeData D G :=
  fun y => (all_orders h y).mono fun _ hp => hp.2

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.level_shift
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.positive_derivatives
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.all_orders
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.all_derivatives
