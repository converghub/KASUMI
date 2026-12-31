import ImpactDiffuseFrontShearGap
import ImpactDiffuseFrontShearOffset
import ImpactDiffuseFrontShearReplay

/-!
One compact smooth alteration of a common material, invisible in the full adaptive transcript,
shifts every mixed state by the same amount on an entire compact set of uninspected incident
strengths. The target set may have positive length. There is no dependence on the laboratory
speed, waves, time or lateral position.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Calorimetry Observation

variable {w : Medium} (T : Campaign w)

def baseRegime (w : Medium) : Regime := setup w 2 0 (by norm_num)

def allowed : Set Plane :=
  freeRegion T ∩ Observation.hidden positive (occupied (baseRegime w))

theorem allowed_open : IsOpen (allowed T) :=
  (free_open T).inter (hidden_open positive_open)

theorem undetected {H : Plane → ℝ} (hp : Observation.Probe (allowed T) H) :
    ∀ᶠ u : ℝ in 𝓝 0, let G := vary (nominal w) H u
      Common w G ∧ result T G = result T (nominal w) ∧
      (∀ p ∉ allowed T, G =ᶠ[𝓝 p] nominal w) ∧
      ∀ v ∈ columns T, DiffuseFront.profile v G = DiffuseFront.profile v (nominal w) := by
  let D := baseRegime w
  have hc : Observation.Probe (Observation.hidden positive (DiffuseFront.experiment D).S) H :=
    ⟨hp.1,hp.2.1,hp.2.2.trans inter_subset_right⟩
  filter_upwards [compact_effect (DiffuseFront.experiment D) hc] with u hu
  let G := vary (nominal w) H u
  have hg : Common w G := common D _ hu.1
  have hn (p : Plane) (h : p ∉ allowed T) : G =ᶠ[𝓝 p] nominal w := unaltered D hp u p h
  have hs (v : ℝ) (hv : v ∈ columns T) :
      DiffuseFront.profile v G = DiffuseFront.profile v (nominal w) :=
    (profile_iff _).mpr (fun p hv' => hn p (fun h => h.1 (hv'.symm ▸ hv)))
  refine ⟨hg,(result_match T _).mpr ⟨?_,?_⟩,hn,hs⟩
  · intro R hr
    apply preserved_trial G R hg
    apply hs
    rw [columns,List.mem_toFinset,List.mem_append]
    exact .inl (List.mem_map.mpr ⟨R,hr,rfl⟩)
  intro p hp'
  exact hn p (fun h => protect_inspection T p hp' h.1)

def GermShift (D : Regime) (G : Plane → ℝ) (u : ℝ) :=
  ∀ y, G =ᶠ[𝓝 (hiddenState D y)] (fun p => energy D p + u)

def UniformOffset (K : Set ℝ) :=
  ∃ (H : Plane → ℝ) (d : ℝ), Observation.Probe (allowed T) H ∧
    (∀ p, H p ∈ Icc (0:ℝ) 1) ∧ 0 < d ∧
    ∀ u : ℝ, |u| < d →
      let G := vary (nominal w) H u
      Common w G ∧ result T G = result T (nominal w) ∧
      (∀ p ∉ allowed T, G =ᶠ[𝓝 p] nominal w) ∧
      (∀ v ∈ columns T, DiffuseFront.profile v G = DiffuseFront.profile v (nominal w)) ∧
      ∀ D : Regime, D.toMedium = w → D.mach ∈ K → GermShift D G u

theorem common_offset (K : Set ℝ) (hk : IsCompact K) (h : K ⊆ Ioi 1)
    (hu : K ⊆ unobstructed T) : UniformOffset T K := by
  have hs : closedStrip w K ⊆ allowed T :=
    subset_inter (avoiding T K hu) (strip_unseen w K (baseRegime w) rfl h)
  have hco := strip_compact w K hk h
  obtain ⟨r,hρ,hi⟩ := hco.exists_cthickening_subset_open (allowed_open T) hs
  obtain ⟨H,hh,hc,ht,hb,he⟩ := cutoff hco.cthickening (allowed_open T) hi
  have hp : Observation.Probe (allowed T) H := ⟨hh,hc,ht⟩
  obtain ⟨d,hd,hr⟩ := Metric.mem_nhds_iff.mp (undetected T hp)
  refine ⟨H,d,hp,hb,hd,fun u hv => ?_⟩
  obtain ⟨hg,hl,hn,hq⟩ := hr (show u ∈ Metric.ball (0 : ℝ) d by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero])
  refine ⟨hg,hl,hn,hq,fun D hw hm y => ?_⟩
  have hn' := Metric.isOpen_thickening.mem_nhds
    (Metric.self_subset_thickening hρ _ (strip_covers w K D hw hm y))
  filter_upwards [hn'] with p hp'
  rw [nominal_eq D hw,vary,he _ (Metric.thickening_subset_cthickening _ _ hp'),mul_one]

theorem continuum (l r : ℝ) (hl : 1 ≤ l) (hr : l < r) :
    ∃ a b, l < a ∧ a < b ∧ b < r ∧ UniformOffset T (Icc a b) := by
  obtain ⟨a,b,h₁,h₂,h₃,hh⟩ := open_interval T l r hr
  exact ⟨a,b,h₁,h₂,h₃,common_offset T _ isCompact_Icc
    (fun _ hm => (hl.trans_lt h₁).trans_le hm.1) hh⟩

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.allowed_open
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.undetected
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.common_offset
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.continuum
