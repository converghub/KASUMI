import InteractionReach
import InteractionInversion

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]
variable (W : Aperture a Ω) (s : Instant a) (N : ℕ) (ε η : ℝ) (v : Channels)

/-- This is a condition on the observed center. The list witnessing it need
not be the unknown list that generated the data. -/
def inImage : Prop :=
  0 ≤ (view W s N ε η v).remaining ∧ ∃ S : Buried.Train a, S.points.length=N ∧
    expected S s = (view W s N ε η v).center

theorem noiseless_image (S : Buried.Train a) (hn : S.points.length=N) (he : 0 ≤ ε) (hh : 0 ≤ η) :
    inImage W s N ε η (mass (response W s) • expected S s) := by
  have hc := contains_train s S hn
  simp only [inImage,view,recover_pair,clamp_same hc,gap₁,sub_self,abs_zero,add_zero,sub_zero]
  exact ⟨div_nonneg (add_nonneg he hh) (positive_mass _).le,S,hn,rfl⟩

theorem train_range (hi : inImage W s N ε η v) (d : ℝ)
    (hd : d ∈ Icc (-leftCost (view W s N ε η v)) (rightCost (view W s N ε η v))) :
    let C := view W s N ε η v
    ∃ U : Buried.Train a, U.points.length=N ∧ feasible C (expected U s) ∧
      together (expected U s) = together C.center + d := by
  let C := view W s N ε η v
  obtain ⟨_,S,hn,hS⟩ := hi
  change expected S s = C.center at hS
  have h₁ : -d ≤ leftCost C := neg_le.mp hd.1
  have h₂ : d ≤ rightCost C := hd.2
  rcases le_total d 0 with he|he
  · have hm := h₁.trans (min_le_right _ _)
    have hl : -d ≤ together (expected S s)-together (lowPair a S.points.length s) := by
      rw [hn,hS];exact hm
    obtain ⟨U,hu,hg,hq⟩ := attain_down S s (neg_nonneg.mpr he) hl
    rw [hS] at hg hq
    rw [sub_neg_eq_add] at hq
    have hu' := hu.trans hn
    exact ⟨U,hu',⟨contains_train s U hu',hg.le.trans (h₁.trans (min_le_left _ _))⟩,hq⟩
  have hm := h₂.trans (min_le_right _ _)
  have hl : d ≤ together (highPair a S.points.length s)-together (expected S s) := by
    rw [hn,hS];exact hm
  obtain ⟨U,hu,hg,hq⟩ := attain_up S s he hl
  rw [hS] at hg hq
  have hu' := hu.trans hn
  exact ⟨U,hu',⟨contains_train s U hu',hg.le.trans (h₂.trans (min_le_left _ _))⟩,hq⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.noiseless_image
#print axioms Kasumi.Interaction.train_range
