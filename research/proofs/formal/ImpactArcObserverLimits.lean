import ImpactArcObserverCandidates

/-! The closed interval used for the sharp errors is obtained by maxima and minima of finite columns. Endpoint membership uses the strict tests, including when an active noisy bound ties a thermodynamic one. -/
noncomputable section
namespace Kasumi.Impact.Atlas.ArcObserver
open Coupled MeasureTheory Set Filter PhaseAffine
open scoped Topology

open Kasumi.Impact.Envelope
open Crossing (Profile)
open Curved (shock)
open Rail (Rig layers)
open Rail.Stability
open Rail.Window (MaterialConditions)
open Reinforced (Material)
open Calorimetry

variable {r : Rig} {w : ℝ} {S : Material}

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable (r : Rig) (R : ι → Sample) (C : κ → Channel) (ε : ℝ)
open scoped Classical

theorem interior_numeric (hh : ¬ (atHidden r R).Nonempty)
    (hn : (tested r R C ε).Nonempty) :
    Ioo (lowerEdge r R C ε) (upperEdge r R C ε) ⊆ tested r R C ε := by
  obtain ⟨q₀,h₀⟩ := hn
  intro q hq
  rw [mem_Ioo,lowerEdge,upperEdge,Finset.max'_lt_iff,Finset.lt_min'_iff] at hq
  refine ⟨⟨fun ⟨i,hi⟩ => (unseen r R hh i hi).elim,fun _ => ⟨?_,?_⟩⟩,?_⟩
  · intro i
    apply (reverse_price r).lt_iff_lt.mp
    rw [inverse_price]
    exact hq.2 _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  · intro t ht
    apply (reverse_price r).lt_iff_lt.mp
    rw [inverse_price]
    exact hq.1 _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ ht)))
  intro j
  by_cases hj : (C j).slope = 0
  · simpa only [hj,zero_mul] using h₀.2 j
  have he : j ∈ live C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  apply (rescale hj _ _).mpr
  exact ⟨(hq.1 _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ he)))).le,(hq.2 _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)))).le⟩

theorem determine_ends {W : Set ℝ} {l u : ℝ} (hn : W.Nonempty) (hl : Ioo l u ⊆ W)
    (hu : W ⊆ Icc l u) : (sInf W,sSup W) = (l,u) := by
  obtain ⟨x,hx⟩ := hn
  have h₁ : BddBelow W := ⟨l,fun _ ht => (hu ht).1⟩
  have h₂ : BddAbove W := ⟨u,fun _ ht => (hu ht).2⟩
  by_cases he : l = u
  · subst u
    have hh : W = {l} := Set.Subset.antisymm (by simpa using hu)
      (singleton_subset_iff.mpr (by rwa [le_antisymm (hu hx).2 (hu hx).1] at hx))
    simp [hh]
  have hp : l < u := lt_of_le_of_ne ((hu hx).1.trans (hu hx).2) he
  have hb := Set.nonempty_Ioo.mpr hp
  have hs : sInf W ≤ sInf (Ioo l u) := le_csInf hb (fun _ ht => csInf_le h₁ (hl ht))
  have ht : sSup (Ioo l u) ≤ sSup W := csSup_le hb (fun _ ht => le_csSup h₂ (hl ht))
  rw [csInf_Ioo hp] at hs
  rw [csSup_Ioo hp] at ht
  exact Prod.ext (le_antisymm hs (le_csInf ⟨x,hx⟩ (fun _ ht => (hu ht).1)))
    (le_antisymm (csSup_le ⟨x,hx⟩ (fun _ ht => (hu ht).2)) ht)

theorem finite_limits (hn : (tested r R C ε).Nonempty)
    (hb : tested r R C ε ⊆ Ioo 0 (cap r)) :
    (sInf (tested r R C ε),sSup (tested r R C ε)) = limits r R C ε := by
  unfold limits
  split
  next hh =>
    apply determine_ends hn (by simp)
    intro t ht
    rw [fixed_rate r R C ε hh ht]
    exact ⟨le_rfl,le_rfl⟩
  next hh =>
    exact determine_ends hn (interior_numeric r R C ε hh hn) (enclose_numeric r R C ε hh hb)

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.interior_numeric
#print axioms Kasumi.Impact.Atlas.ArcObserver.determine_ends
#print axioms Kasumi.Impact.Atlas.ArcObserver.finite_limits
