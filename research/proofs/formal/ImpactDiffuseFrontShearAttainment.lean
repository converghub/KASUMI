import ImpactDiffuseFrontShearCost

/-!
A fixed list meets the joint lower bound. The waveform for each prescribed measurement can be
chosen independently in advance, including the nonzero through-flux examples. No germ queries
are needed.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Calorimetry

variable {w : Medium}

def install : List (Trial w) → Campaign w
  | [] => .stop
  | R::L => .launch R (fun _ => install L)

theorem installed (L : List (Trial w)) : trials (install L) = L ∧ sites (install L) = [] := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons R L ih => simp [install,trials,sites,ih.1,ih.2]

def detector (D : Regime) (h : D.toMedium = w) (P : Waves) (a b : ℝ) : Trial w :=
  ⟨D,h,P,directGauge P (differential D a b)⟩

theorem scheduled (D : Regime) (h : D.toMedium = w) (P : Waves) (a b : ℝ) (L : List (Trial w))
    (hs : detector D h P a b ∈ L) : Determines D (result (install L)) a b := by
  intro G hg hl Q
  have hu := (hg D rfl P).unsheared.accounts.1
  rw [nominal_eq D h] at hl
  have he := ((result_match (install L) G).mp hl).1 (detector D h P a b)
    (by rwa [(installed L).1])
  rw [←nominal_eq D h] at he
  change display (directGauge P (differential D a b)) G =
    display (directGauge P (differential D a b)) (energy D) at he
  rw [erase_display,erase_display] at he
  change display (differential D a b) G = display (differential D a b) (energy D) at he
  rw [single_display _ _ hu,base_display] at he
  rw [heat_same]
  exact he

variable {ι : Type} [Fintype ι] (D : ι → Regime) (n : ι → ℕ) (a b : ∀ i, Fin (n i) → ℝ)
variable (hw : ∀ i, (D i).toMedium = w)

include hw in
theorem campaign_attained (P : ∀ i, Fin (n i) → Waves) :
    ∃ T : Campaign w, (trials T).length = ∑ i, n i ∧ sites T = [] ∧
      ∀ i j, detector (D i) (hw i) (P i j) (a i j) (b i j) ∈ trials T ∧
        Determines (D i) (result T) (a i j) (b i j) := by
  classical
  let r (q : Σ i, Fin (n i)) := detector (D q.1) (hw q.1) (P q.1 q.2) (a q.1 q.2) (b q.1 q.2)
  let L := Finset.univ.toList.map r
  refine ⟨install L,?_,(installed L).2,fun i j => ?_⟩
  · rw [(installed L).1]
    simp [L,Finset.length_toList,Fintype.card_sigma]
  have h : detector (D i) (hw i) (P i j) (a i j) (b i j) ∈ L :=
    List.mem_map.mpr ⟨⟨i,j⟩,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩
  exact ⟨by rwa [(installed L).1],scheduled _ _ _ _ _ L h⟩

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.installed
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.scheduled
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.campaign_attained
