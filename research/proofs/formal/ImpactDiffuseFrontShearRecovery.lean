import ImpactDiffuseFrontShearAmbiguity

/-!
Criteria for recovering a band or a point for all wave pairs of the same material. A missed
band carries a strictly positive minimax lower bound independent of the estimator and of the
wave used for the prediction.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (read : Transcript) (a b y : ℝ)

open Calorimetry

def Determines :=
  ∀ G, Common D.toMedium G → read G = read (energy D) → ∀ P : Waves,
    Calorimetry.shock (experiment D P) G (sensor D P a b).φ = D.heating * max (b-a) 0

def Knows :=
  ∀ G, Common D.toMedium G → read G = read (energy D) → frontHeat D G y = D.heating

variable {D read}

theorem band_criterion {T : Protocol (DiffuseFront.experiment D)}
    (he : ∀ G, read G = logbook T G) :
    Determines D read a b ↔ solvable T (differential D a b) := by
  rw [←identifiable]
  constructor
  · intro h G hg hl
    have hx := h G (common D G hg.1) ((he _).trans (hl.trans (he _).symm)) ⟨rest,rest⟩
    rw [heat_same] at hx
    change display _ G = display _ (energy D)
    rw [single_display a b hg,base_display]
    exact hx
  intro h G hg hl P
  have ho := (hg D rfl P).unsheared.accounts.1
  have hx := h G ho ((he _).symm.trans (hl.trans (he _)))
  change display _ G = display _ (energy D) at hx
  rw [single_display a b ho,base_display] at hx
  rw [heat_same]
  exact hx

theorem point_criterion {T : Protocol (DiffuseFront.experiment D)}
    (he : ∀ G, read G = logbook T G) :
    Knows D read y ↔ hiddenState D y ∈ probes T := by
  rw [←DiffuseFront.point_iff]
  constructor
  · intro h G hg hl
    exact h G (common D G hg.accounts.1.1) ((he _).trans (hl.trans (he _).symm))
  intro h G hg hl
  exact h G (hg D rfl ⟨rest,rest⟩).unsheared ((he _).symm.trans (hl.trans (he _)))

theorem point_iff {P : Waves} (T : Protocol (experiment D P)) :
    Knows D (logbook T) y ↔ hiddenState D y ∈ probes T := by
  rw [point_criterion y (transcript T),reduced_points]

theorem estimation_limit {V : Set Plane} (h : Ambiguous D read V a b) :
    ∃ r : ℝ, 0 < r ∧ ∀ estimate : List Answer → ℝ, ∃ G,
      Common D.toMedium G ∧ read G = read (energy D) ∧
      (∀ p ∉ V, G =ᶠ[𝓝 p] energy D) ∧ ∀ P : Waves,
      r ≤ |estimate (read G) - Calorimetry.shock (experiment D P) G (sensor D P a b).φ| := by
  obtain ⟨H,d,_,hd,hh⟩ := h
  have hp := half_pos hd
  have hu := half_lt_self hd
  refine ⟨d/2,hp,fun f => ?_⟩
  rcases le_total (f (read (energy D))) (D.heating*(b-a)) with hc|hc
  · obtain ⟨he,hg,hl,hs⟩ := hh (d/2) (by rwa [abs_of_pos hp])
    refine ⟨_,he,hl,hg,fun P => ?_⟩
    rw [hl,(hs P).2.2]
    refine le_trans ?_ (neg_le_abs _)
    linarith only [hc]
  obtain ⟨he,hg,hl,hs⟩ := hh (-(d/2)) (by rwa [abs_neg,abs_of_pos hp])
  refine ⟨_,he,hl,hg,fun P => ?_⟩
  rw [hl,(hs P).2.2]
  refine le_trans ?_ (le_abs_self _)
  linarith only [hc]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.band_criterion
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.point_criterion
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.point_iff
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.estimation_limit
