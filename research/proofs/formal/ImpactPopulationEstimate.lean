import ImpactPopulationRadius

/-! A predictor based only on known channels, stopped increment, frozen scalar sensors and the finite two-coordinate error bounds. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {I : Type} [Fintype I] {E : Experiment I} {G H : Plane → ℝ}

open Control Film

variable (V : Region E)

open Kasumi.Impact.Price (charge peak exactOn fee_nonneg)
variable (P : Protocol E) {N : Type} [Fintype N]
variable (B : (N → ℝ) →ₗ[ℝ] Index P → ℝ)
variable {r s ε D : ℝ}

def estimate (c : Index P → ℝ) (D : ℝ) (values : Index P → ℝ) (points : Plane → ℝ) :=
  entries V D (decode P (capture V) c values points) 0 0

theorem conservative (c : Index P → ℝ) (inc : ℝ) (values : Index P → ℝ) (points : Plane → ℝ) :
    ∑ j, estimate V P c (inc - storage V) values points j =
      inc + exterior E.p current V.walls V.a V.b := by
  rw [estimate,total_entries,faceInput,storage]
  ring

theorem estimate_bound {c : Index P → ℝ} (hc : rateOK P (capture V) c)
    (hg : observable E G) {e : N → ℝ} (he : ‖e‖ ≤ ε) {x y z : ℝ}
    (h : CoupledErrors D r s x y z) :
    let m := flowTable V G x y z
    let d := estimate V P c D (readout P B G e) G
    let W := ε * charge B 0 c
    (∀ j, |m j - d j| ≤ widths W r s j) ∧
    (∀ w : Table, |w ⬝ᵥ m - w ⬝ᵥ d| ≤ radius w W r s) := by
  obtain ⟨u,v,hu,hv,rfl,rfl,rfl⟩ := error_coordinates.mp h
  have ht := global_bound P (capture V) B 0 ((cancels P (capture V) c).mp hc) ε G hg e he
  simp only [wanted,LinearMap.zero_apply,add_zero] at ht
  rw [abs_sub_comm] at ht
  rw [restore V hg]
  exact ⟨simultaneous V _ ht hu hv,fun w => weighted V w _ ht hu hv⟩

theorem determined_weight (w : Table) (hw : w 0 = w 8) (D Q T u v : ℝ) :
    w ⬝ᵥ entries V D Q u v - w ⬝ᵥ entries V D T 0 0 =
      (w 5-w 6)*u + (w 6-w 7)*v := by
  rw [series,hw,sub_self,zero_mul,zero_add]

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.conservative
#print axioms Kasumi.Impact.Atlas.Calorimetry.estimate_bound
#print axioms Kasumi.Impact.Atlas.Calorimetry.determined_weight
