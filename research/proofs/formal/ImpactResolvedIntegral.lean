import ImpactResolvedAtlas

/-! Equality for arbitrary supported weights is algebraic. For actual
measurements, all seven integrals below exist whenever one representative
of the visible loads has regular heat densities. This allows arbitrary
values of the decoder away from the observed portions of the faces. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Resolved
open Coupled Flow MeasureTheory Set

variable {α : Type}

def FaceIntegrals (F : Edge α → ℝ) : Patch α → Scalar → Prop
  | .leaf _, _ => True
  | .split g l r, φ =>
    FaceIntegrals F l ((side g (-1)).indicator φ) ∧
    FaceIntegrals F r ((side g 1).indicator φ) ∧
    Integrable (fun y => F (meet g l r y) * φ (face g y)) volume

variable {A : Set X} {φ : Scalar}

theorem face_integrals {F H : Edge α → ℝ} {p : Patch α}
    (h : OnEdges (fun e => F e = H e) p A) (hh : RegularFaces H p)
    (hs : Function.support φ ⊆ A) (hp : Nice φ) (hc : HasCompactSupport φ) :
    FaceIntegrals F p φ := by
  induction p generalizing A φ with
  | leaf => trivial
  | split g l r hl hr =>
    rw [OnEdges] at h
    rw [RegularFaces] at hh
    rw [FaceIntegrals]
    refine ⟨hl h.1 hh.1 (inside hs) (hp.restrict (side_open g _).measurableSet)
      (support_indicator hc _),hr h.2.1 hh.2.1 (inside hs)
      (hp.restrict (side_open g _).measurableSet) (support_indicator hc _),?_⟩
    apply (area_able g hh.2.2 hp hc).congr
    filter_upwards [h.2.2] with y hy
    by_cases he : face g y ∈ A
    · simp only [Function.comp_apply,hy he]
    simp only [if_outside hs he,mul_zero]

variable {I : Type} [Fintype I] {p : Mesh I} {M : I → Model} {J K : Loads I}

structure IntegrableReadings (p : Mesh I) (J : Loads I) (φ : Scalar) : Prop where
  compression : Integrable (fun x => bulk p Coupled.compression x * φ x) volume
  drag : Integrable (fun x => bulk p Coupled.drag x * φ x) volume
  fluid : Integrable (fun x => bulk p Flow.fluid x * φ x) volume
  solid : Integrable (fun x => bulk p Flow.solid x * φ x) volume
  pressure : FaceIntegrals (Flow.pressure J) p φ
  front : FaceIntegrals (Flow.front J) p φ
  sliding : FaceIntegrals (Flow.sliding J) p φ

theorem integrable_agree (h : OnEdges (fun e => J e = K e) p A)
    (hm : MeasurableHeat p K) (hs : Function.support φ ⊆ A)
    (hp : Nice φ) (hc : HasCompactSupport φ) : IntegrableReadings p J φ := by
  refine ⟨volume_able (select_nice hm.compression) hp hc,
    volume_able (select_nice hm.drag) hp hc,
    volume_able (select_nice hm.fluid) hp hc,
    volume_able (select_nice hm.solid) hp hc,
    face_integrals (edges_mono h ?_) hm.pressure hs hp hc,
    face_integrals (edges_mono h ?_) hm.front hs hp hc,
    face_integrals (edges_mono h ?_) hm.slip hs hp hc⟩
  · intro e he
    rw [pressure,pressure,he]
  · intro e he
    rw [front,front,he]
  intro e he
  rw [sliding,sliding,he]

theorem integrable_exact (h : OnEdges (Labelled M J) p A)
    (hm : MeasurableHeat p J) (hs : Function.support φ ⊆ A)
    (hp : Nice φ) (hc : HasCompactSupport φ) : IntegrableReadings p (decode M) φ :=
  integrable_agree (edges_exact h) hm hs hp hc

def RegularField (M : I → Model) (p : Mesh I) (A : Set X) :=
  AdmissibleField M p A ∧ ∃ J, OnEdges (Labelled M J) p A ∧ MeasurableHeat p J

theorem field_representative (h : AdmissibleField M p A)
    (hj : OnEdges (Labelled M J) p A) : CoupledLaw p J A := by
  refine ⟨h.1,edges_mono (edges_and h.2 hj) ?_⟩
  exact fun _ he => ⟨he.1.1.1,fun i => ⟨forget (he.2 i),he.1.1.2 i⟩⟩

theorem regular_iff :
    RegularField M p A ↔ ∃ J, CoupledLaw p J A ∧ OnEdges (Labelled M J) p A ∧
      MeasurableHeat p J := by
  constructor
  · rintro ⟨h,J,hj,hm⟩
    exact ⟨J,field_representative h hj,hj,hm⟩
  rintro ⟨J,h,hj,hm⟩
  exact ⟨existence_iff.mpr ⟨J,h,hj⟩,J,hj,hm⟩

theorem probe_balance (h : RegularField M p A) (hc : SmoothFlux p)
    (hp : Test φ) (hs : Function.support φ ⊆ A) :
    IntegrableReadings p (decode M) φ ∧
    observed p φ - work p (decode M) φ = ∑ i, heats p (decode M) φ i := by
  obtain ⟨J,hj,he,hm⟩ := regular_iff.mp h
  refine ⟨integrable_exact he hm hs (nice hp.smooth.continuous) hp.cpt,?_⟩
  obtain ⟨e,f⟩ := readings_exact he hs
  rw [e,f]
  exact five hc hj hm hp hs

end Kasumi.Impact.Atlas.Resolved
#print axioms Kasumi.Impact.Atlas.Resolved.face_integrals
#print axioms Kasumi.Impact.Atlas.Resolved.integrable_agree
#print axioms Kasumi.Impact.Atlas.Resolved.integrable_exact
#print axioms Kasumi.Impact.Atlas.Resolved.field_representative
#print axioms Kasumi.Impact.Atlas.Resolved.regular_iff
#print axioms Kasumi.Impact.Atlas.Resolved.probe_balance
