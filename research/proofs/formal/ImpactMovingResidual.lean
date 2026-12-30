import ImpactMovingRows

/-! Integrate the representation on conservation rows. This is equality
of the full residuals for every probe. In particular no constitutive
assumption, interface admissibility or open observation region is
required for covariance of a regular weak solution. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine MeasureTheory Set
open Flow (Qty)

variable (c : Vec) {I : Type} {p : Flow.Mesh I} {φ : Scalar}

theorem mix_volume {u : Qty → Scalar} (hu : ∀ r, Nice (u r)) (ht : Nice φ)
    (hc : HasCompactSupport φ) (q : Qty) :
    volumeTerm (fun x => mix c q (fun r => u r x)) φ =
      mix c q (fun r => volumeTerm (u r) φ) := by
  simp only [volumeTerm,←mix_mul]
  exact integral_mix c q (u := fun r x => u r x * φ x) fun r => volume_able (hu r) ht hc

theorem mix_area (g : Graph) {u : Qty → Vec → ℝ} (hu : ∀ r, Nice (u r))
    (ht : Nice φ) (hc : HasCompactSupport φ) (q : Qty) :
    area g (fun y => mix c q (fun r => u r y)) φ =
      mix c q (fun r => area g (u r) φ) := by
  simp only [area,←mix_mul]
  exact integral_mix c q (u := fun r y => u r y * φ (face g y))
    fun r => area_able g (hu r) ht hc

theorem mix_account {V : Qty → Flow.State I → Scalar} {F : Qty → Flow.Face I → ℝ}
    (hv : ∀ r, Every (fun m => Nice (V r m)) p) (hf : ∀ r, RegularFaces (F r) p)
    (ht : Nice φ) (hc : HasCompactSupport φ) (q : Qty) :
    account (fun m x => mix c q (fun r => V r m x)) (fun e => mix c q (fun r => F r e)) p φ =
      mix c q (fun r => account (V r) (F r) p φ) := by
  induction p generalizing φ with
  | leaf m => exact mix_volume c (u := fun r => V r m) hv ht hc q
  | split g l r hl hr =>
    simp only [Every] at hv
    simp only [RegularFaces] at hf
    have a := hl (fun k => (hv k).1) (fun k => (hf k).1)
      (ht.restrict (side_open g (-1)).measurableSet) (support_indicator hc _)
    have b := hr (fun k => (hv k).2) (fun k => (hf k).2.1)
      (ht.restrict (side_open g 1).measurableSet) (support_indicator hc _)
    have e := mix_area c g (u := fun k => F k ∘ meet g l r) (fun k => (hf k).2.2) ht hc q
    simp only [account,splice,mix_add,a,b]
    exact congrArg (_ + ·) e

theorem mix_readout (hp : Spatial p) (i : I) (q : Qty) (φ : Scalar) (x : X) :
    Wedge.work (φ ∘ pull c) (readout (mesh c p) (Flow.flux i q)) x =
      mix c q (fun r => Wedge.work φ (readout p (Flow.flux i r)) (pull c x)) := by
  let C : Qty → Current := fun r => readout p (Flow.flux i r)
  let B : Flow.State I → Current := fun m k y => mix c q (fun r => Flow.flux i r m k y)
  rw [readout_mesh c (C := B) hp (flux_mix c i q),work_carry]
  exact work_mix c q C φ (pull c x)

theorem integral_readout (hp : Spatial p) (h : Flow.SmoothFlux p)
    (i : I) (q : Qty) (ht : Test φ) :
    (∫ x, Wedge.work (φ ∘ pull c) (readout (mesh c p) (Flow.flux i q)) x) =
      mix c q (fun r => ∫ x, Wedge.work φ (readout p (Flow.flux i r)) x) := by
  let u : Qty → Scalar := fun r => Wedge.work φ (readout p (Flow.flux i r))
  have hu (r : Qty) : Integrable (u r) volume :=
    work_integrable (global_weak (h i r)).coeff ht
  simp only [mix_readout c hp]
  exact (pull_integral c (fun y => mix c q (fun r => u r y))).trans (integral_mix c q hu)

variable [Fintype I] {J : Flow.Loads I} {A : Set X}

theorem source_account (hp : Spatial p) (h : Flow.RegularData p J)
    (i : I) (q : Qty) (ht : Nice φ) (hc : HasCompactSupport φ) :
    account (Flow.source i q) (Flow.rhs (loads c J) i q) (mesh c p) (φ ∘ pull c) =
      mix c q (fun r => account (Flow.source i r) (Flow.rhs J i r) p φ) := by
  rw [←mix_account c (h.bulk i) (h.faces i) ht hc q]
  exact account_mesh c hp (all_leaves p fun m x => source_mix c i q m x)
    (fun _ => rhs_mix c J i q) φ

theorem residual_mesh (hp : Spatial p) (h : Flow.RegularData p J)
    (i : I) (q : Qty) (ht : Test φ) :
    Flow.residual (mesh c p) (loads c J) i q (φ ∘ pull c) =
      mix c q (fun r => Flow.residual p J i r φ) := by
  simp only [Flow.residual,Atlas.defect,integral_readout c hp h.fluxes i q ht,
    source_account c hp h i q (nice ht.smooth.continuous) ht.cpt,mix_add]

theorem probe_tsupport (φ : Scalar) : tsupport (φ ∘ pull c) = pull c ⁻¹' tsupport φ := by
  change closure (frameMap c ⁻¹' Function.support φ) = frameMap c ⁻¹' closure (Function.support φ)
  exact ((frameMap c).preimage_closure (Function.support φ)).symm

theorem regular_distribution (hp : Spatial p) (h : Flow.RegularData p J)
    (hd : Flow.Distribution p J A) :
    Flow.Distribution (mesh c p) (loads c J) (pull c ⁻¹' A) := by
  intro i q ψ ht hs
  have hs' : tsupport (ψ ∘ pull (-c)) ⊆ A := by
    rw [probe_tsupport]
    exact (preimage_mono hs).trans (preimage_cancel c A).subset
  have e (r : Qty) : Flow.residual p J i r (ψ ∘ pull (-c)) = 0 :=
    hd i r _ (probe_test (-c) ht) hs'
  have he := residual_mesh c hp h i q (probe_test (-c) ht)
  simp only [probe_cancel,e,mix_zero] at he
  exact he

theorem distribution_iff (hp : Spatial p) (h : Flow.RegularData p J) :
    Flow.Distribution (mesh c p) (loads c J) (pull c ⁻¹' A) ↔ Flow.Distribution p J A := by
  refine ⟨fun hd => ?_,regular_distribution c hp h⟩
  simpa only [mesh_cancel,loads_cancel,preimage_cancel] using
    regular_distribution (-c) (spatial_mesh c hp) (regular_data c hp h) hd

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.mix_volume
#print axioms Kasumi.Impact.Atlas.Boost.mix_area
#print axioms Kasumi.Impact.Atlas.Boost.mix_account
#print axioms Kasumi.Impact.Atlas.Boost.mix_readout
#print axioms Kasumi.Impact.Atlas.Boost.integral_readout
#print axioms Kasumi.Impact.Atlas.Boost.source_account
#print axioms Kasumi.Impact.Atlas.Boost.residual_mesh
#print axioms Kasumi.Impact.Atlas.Boost.probe_tsupport
#print axioms Kasumi.Impact.Atlas.Boost.regular_distribution
#print axioms Kasumi.Impact.Atlas.Boost.distribution_iff
