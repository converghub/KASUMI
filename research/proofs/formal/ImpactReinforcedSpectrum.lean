import ImpactReinforcedResized

/-! Two independently prescribed normal responses for a single
smooth caloric correction. Every extra tested volume has the same
first jet and even the same germ away from the two wave volumes. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig)

structure AxialData (r : Rig) (S : Material) (f : ℝ → ℝ) (Q : Bool → ℝ) (m : ℝ) : Prop where
  front : FrontReadings r S f
  margin : 0 < m
  stable : ∀ j i (x : X) (hx : x ∈ Rail.domain r.d), 1 ≤ x 2 → TestBound r S f m j i x hx
  readings : ∀ j i (x : X) (hx : x ∈ Rail.domain r.d), 1 ≤ x 2 →
    reading r j i S f x hx (axial 1) (axial 1) 0 = Q j

structure PreservedVolumes (r : Rig) (V : Set ℝ) (ε : ℝ) (f : ℝ → ℝ) : Prop where
  small : Small f ε
  measured : ∀ τ ∈ V ∪ sites r, f τ = 0 ∧ HasDerivAt f 0 τ
  germs : ∀ τ ∈ V, τ ∉ sites r → f =ᶠ[𝓝 τ] fun _ => 0

variable {r : Rig} {S : Material} {f : ℝ → ℝ} {Q : Bool → ℝ} {w m ε : ℝ} {V : Set ℝ}

theorem spectrum_necessary (h : Twin r w S) (ha : AxialData r S f Q m)
    (hF : ContDiff ℝ 2 f) (j : Bool) :
    relaxationGap r j < Q j := by
  have hx : station r ∈ Rail.domain r.d :=
    (rail_window (r := r)).inside (Rail.contains (window_pos r) (by norm_num) (by norm_num))
  have hy := (station_solid r).le
  have hz := smooth_second (hF.contDiffAt (x := site r j))
  rw [←ha.readings j false _ hx hy]
  exact axial_strict j false h hz hx hy ha.margin (ha.stable j false _ hx hy)

def prescribed (r : Rig) (Q : Bool → ℝ) (τ : ℝ) :=
  if τ = site r false then coefficient r Q false else coefficient r Q true

theorem prescribed_site (r : Rig) (Q : Bool → ℝ) (j : Bool) :
    prescribed r Q (site r j) = coefficient r Q j := by
  cases j
  · exact if_pos rfl
  exact if_neg (distinct_sites r).ne

def uncorrected (r : Rig) (j : Bool) := relaxed r j 0 + relaxationGap r j

def Identified (r : Rig) (V : Set ℝ) (Q : Bool → ℝ) :=
  ∀ j, Accumulates V (site r j) → Q j = uncorrected r j

theorem choose_chart_when (hQ : Identified r V Q) (hε : 0 < ε) :
    ∃ f, PreservedVolumes r V ε f ∧ ∀ τ ∈ sites r, AtVolume f τ (prescribed r Q τ) := by
  have hz : ∀ τ ∈ sites r, Accumulates V τ → prescribed r Q τ = 0 := by
    rintro _ ⟨j,rfl⟩ hj
    simp [prescribed_site,coefficient,hQ j hj,uncorrected,relaxed]
  obtain ⟨g,hg,hi,ho⟩ := interpolate_when (sites_finite r) (prescribed r Q) hε hz
  refine ⟨g,⟨hg,fun τ ht => ?_,ho⟩,hi⟩
  by_cases hn : τ ∈ sites r
  · exact ⟨correction_value (hi τ hn),correction_slope (hi τ hn)⟩
  have he := ho τ (ht.resolve_right hn) hn
  exact ⟨he.eq_of_nhds,(hasDerivAt_const τ (0:ℝ)).congr_of_eventuallyEq he⟩

theorem choose_chart (r : Rig) (Q : Bool → ℝ) (hV : V.Finite) (hε : 0 < ε) :
    ∃ f, PreservedVolumes r V ε f ∧ ∀ τ ∈ sites r, AtVolume f τ (prescribed r Q τ) :=
  choose_chart_when (fun _ h => False.elim (not_accumulating hV _ h)) hε

theorem spectrum_sufficient (hQ : ∀ j, relaxationGap r j < Q j)
    (h : Twin r w S) (hw : chartWeight r (commonFloor r Q) ≤ w)
    (hf : ∀ τ ∈ sites r, AtVolume f τ (prescribed r Q τ)) :
    AxialData r S f Q (resizedMargin r (commonFloor r Q)) := by
  have hz (j : Bool) : AtVolume f (site r j) (coefficient r Q j) := by
    rw [←prescribed_site]
    exact hf _ ⟨j,rfl⟩
  have h₀ := common_floor_pos hQ
  refine ⟨all_fronts h hf,resized_margin_pos _ h₀,
    fun j i _ hx hy => resized_bound j i h (centered_second (hz j)) h₀ (common_floor_le _ _ j) hw hx hy,?_⟩
  intro j i x hx hy
  rw [(axial_rates j i h (centered_second (hz j)) hx hy).1,coefficient_spec,sub_add_cancel]

theorem spectrum_chart (r : Rig) (Q : Bool → ℝ) (hV : V.Finite) (hε : 0 < ε) :
    (∃ w S f m, Twin r w S ∧ PreservedVolumes r V ε f ∧ AxialData r S f Q m) ↔
      ∀ j, relaxationGap r j < Q j := by
  constructor
  · rintro ⟨_,_,_,_,h,hf,ha⟩
    exact spectrum_necessary h ha (hf.small.smooth.of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
  intro hQ
  obtain ⟨g,hg,hi⟩ := choose_chart r Q hV hε
  let w := max (weight r) (chartWeight r (commonFloor r Q))
  have h := homogeneous r w (le_max_left _ _)
  exact ⟨w,material r w,g,_,h,hg,spectrum_sufficient hQ h (le_max_right _ _) hi⟩

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.spectrum_necessary
#print axioms Kasumi.Impact.Atlas.Reinforced.prescribed_site
#print axioms Kasumi.Impact.Atlas.Reinforced.choose_chart_when
#print axioms Kasumi.Impact.Atlas.Reinforced.choose_chart
#print axioms Kasumi.Impact.Atlas.Reinforced.spectrum_sufficient
#print axioms Kasumi.Impact.Atlas.Reinforced.spectrum_chart
