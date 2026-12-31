import ImpactDiffuseFrontBlend

/-!
Joint realization of arbitrary sufficiently small changes at any finite set of uninspected
mixed states. All individual nonnegative window integrals in the adaptive transcript are
fixed, including both halves of every signed gauge.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Calorimetry Observation

variable {D : Regime} (P : Protocol (experiment D))
variable {V : Set Plane} {n : ℕ} (q : Fin n → Plane)

theorem realization {H : Plane → ℝ}
    (hp : Observation.Probe (Observation.hidden positive (coverage P) ∩ V) H)
    (ht : ∀ p ∈ positive, TightAt 0 cone (vary (energy D) H 1) p)
    (hz : moment (panel P (differential D 0 0)) H = 0) :
    let G := vary (energy D) H 1
    Accounting D G ∧ logbook P G = logbook P (energy D) ∧
      (∀ p ∉ V, G =ᶠ[𝓝 p] energy D) ∧
      ∀ s ∈ windows P, ∀ i, Calorimetry.shock (experiment D) G (s i).φ =
        Calorimetry.shock (experiment D) (energy D) (s i).φ := by
  intro G
  have hv : Observation.Probe (Observation.hidden positive (coverage P)) H :=
    ⟨hp.1,hp.2.1,hp.2.2.trans inter_subset_left⟩
  have he (p) (h : p ∈ coverage P) : G =ᶠ[𝓝 p] energy D :=
    unaltered D hv 1 _ (fun h' => h'.2 (subset_closure h))
  have ho : observable (experiment D) G := by
    refine ⟨⟨ht,fun p h => he p (.inl h)⟩,fun s => ?_⟩
    haveI := finite_sensor s
    change IntegrableOn (vary (energy D) H 1 - energy D) positive _
    simpa only [Pi.sub_def,vary,add_sub_cancel_left,one_mul] using
      (Observation.integrable (μ:=recorded (experiment D) s.φ) hv).integrableOn (s:=positive)
  haveI := panel_finite P (differential D 0 0)
  have hm : Observation.change (panel P (differential D 0 0)) positive
      (G-(experiment D).F) = 0 := by
    rw [show G = vary (experiment D).F H 1 from rfl,probe_change _ _ hv,hz,smul_zero]
  refine ⟨accounting ho,(data_equiv P (differential D 0 0) ho).mpr
    ⟨fun i => by rw [hm,dotProduct_zero],he⟩,
    unaltered D ⟨hp.1,hp.2.1,hp.2.2.trans inter_subset_right⟩ 1,?_⟩
  intro s hs i
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hs
  have hq := congrFun hm (some k,i)
  rw [(balance ho _).2.2.2.2]
  exact sub_eq_self.mpr hq

theorem independent_states (hv : IsOpen V) (hi : Function.Injective q)
    (hq : ∀ i, q i ∈ Observation.hidden positive (coverage P) ∩ V) :
    ∀ᶠ u : Fin n → ℝ in 𝓝 0, ∃ G,
      Accounting D G ∧ logbook P G = logbook P (energy D) ∧
      (∀ p ∉ V, G =ᶠ[𝓝 p] energy D) ∧
      (∀ s ∈ windows P, ∀ i, Calorimetry.shock (experiment D) G (s i).φ =
        Calorimetry.shock (experiment D) (energy D) (s i).φ) ∧
      ∀ i, (G - energy D) (q i) = u i := by
  let W := Observation.hidden positive (coverage P) ∩ V
  have hw : IsOpen W := (hidden_open positive_open).inter hv
  let M := panel P (differential D 0 0)
  haveI : ∀ i, IsFiniteMeasure (M i) := panel_finite P _
  haveI : ∀ i, NoAtoms (M i) := fun _ => atomless D _
  choose H hh hc hz using fun i => invisible_point M (hw.inter (open_chamber q i))
    (show q i ∈ W ∩ chamber q i from ⟨hq i,centered q hi i⟩)
  have hp (i) : Observation.Probe W (H i) :=
    ⟨(hh i).1,(hh i).2.1,(hh i).2.2.trans inter_subset_left⟩
  have hs (i) : tsupport (H i) ⊆ chamber q i := (hh i).2.2.trans inter_subset_right
  have ht : ∀ᶠ u : Fin n → ℝ in 𝓝 0, ∀ i x, x ∈ positive →
      TightAt 0 cone (vary (energy D) (H i) (u i)) x := by
    apply eventually_all.mpr
    intro i
    have hu := perturb cone_open (tight D) (hp i).1 (hp i).2.1
      ((hp i).2.2.trans fun _ h => h.1.1)
    have hl : Tendsto (fun u : Fin n → ℝ => u i) (𝓝 0) (𝓝 0) :=
      (continuous_apply i).continuousAt
    exact hl.eventually hu
  filter_upwards [ht] with u hu
  have h := realization P (offset_probe H u hp) (superpose q H u D hs hu) (offset_moment H u M hp hz)
  refine ⟨_,h.1,h.2.1,h.2.2.1,h.2.2.2,fun i => ?_⟩
  have he := (localized_germ q H u i hs (centered q hi i)).eq_of_nhds
  simp [vary,he,hc]

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.realization
#print axioms Kasumi.Impact.Atlas.DiffuseFront.independent_states
