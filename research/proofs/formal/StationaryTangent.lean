import StationaryDomain
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-! Freeze exactly the coordinates at endpoints of the allowed pressure interval. The strict differential retains every other coordinate. -/
noncomputable section
namespace Kasumi.Buried.Stationary

open Filter Set Topology
variable {J : Type*} [Fintype J] (a : Range) (w x : J → ℝ)

def keep (y : J → ℝ) (i : J) := if x i ∈ Ioo a.lo a.hi then y i else x i

omit [Fintype J] in
theorem fix : keep a x x = x := by
  funext j
  simp [keep]

theorem nearby (hx : ∀ j, Admits a (x j)) :
    ∀ᶠ y in 𝓝 x, ∀ j, Admits a (keep a x y j) := by
  rw [Filter.eventually_all]
  intro j
  by_cases hh : x j ∈ Ioo a.lo a.hi
  · have he : ∀ᶠ y in 𝓝 x, y j ∈ Ioo a.lo a.hi :=
      (continuous_apply j).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hh)
    filter_upwards [he] with y hy
    rw [keep,if_pos hh]
    exact Ioo_subset_Icc_self hy
  exact Eventually.of_forall fun y => by rw [keep,if_neg hh]; exact hx j

theorem local_constrained {K : ℕ} (hx : x ∈ feasible a w K)
    (hmax : IsMaxOn (weighted w invPressure) (feasible a w K) x) :
    IsLocalExtrOn (weighted w invPressure ∘ keep a x)
      {y | ∀ k : Fin K, (constraint w k ∘ keep a x) y = (constraint w k ∘ keep a x) x} x := by
  apply Or.inr
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [nearby a x hx.1] with y hy he
  simp only [Set.mem_setOf_eq,Function.comp_apply,fix] at he ⊢
  exact hmax (show keep a x y ∈ feasible a w K from ⟨hy,fun k => (he k).trans (hx.2 k)⟩)

def tangent (i : J) : (J → ℝ) →L[ℝ] ℝ :=
  if x i ∈ Ioo a.lo a.hi then ContinuousLinearMap.proj i else 0

theorem keep_strict (i : J) :
    HasStrictFDerivAt (fun y => keep a x y i) (tangent a x i) x := by
  by_cases hh : x i ∈ Ioo a.lo a.hi
  · simp only [tangent,keep,if_pos hh]
    exact hasStrictFDerivAt_apply i x
  simp only [tangent,keep,if_neg hh]
  exact hasStrictFDerivAt_const _ _

def differential (du : ℝ → ℝ) : (J → ℝ) →L[ℝ] ℝ :=
  ∑ i, (w i*du (x i)) • tangent a x i

theorem strict_sum (u du : ℝ → ℝ) (hu : ∀ i, HasStrictDerivAt u (du (x i)) (x i)) :
    HasStrictFDerivAt (weighted w u ∘ keep a x) (differential a w x du) x := by
  apply HasStrictFDerivAt.sum (A:=fun i y => w i*u (keep a x y i))
  intro i _
  have hu' : HasStrictDerivAt (fun r => w i*u r) (w i * du (x i)) (keep a x x i) := by
    rw [fix]
    exact (hu i).const_mul (w i)
  have h := hu'.comp_hasStrictFDerivAt x (keep_strict a x i)
  exact h

theorem component [DecidableEq J] (du : ℝ → ℝ) (i : J) (hi : x i ∈ Ioo a.lo a.hi) :
    differential a w x du (Pi.single i 1) = w i*du (x i) := by
  rw [differential,ContinuousLinearMap.sum_apply,Finset.sum_eq_single i]
  · simp [tangent,hi]
  · intro j _ hj
    by_cases hm : x j ∈ Ioo a.lo a.hi <;> simp [tangent,hm,hj,Pi.single_apply]
  exact fun h => (h (Finset.mem_univ i)).elim

end Kasumi.Buried.Stationary
#print axioms Kasumi.Buried.Stationary.fix
#print axioms Kasumi.Buried.Stationary.nearby
#print axioms Kasumi.Buried.Stationary.local_constrained
#print axioms Kasumi.Buried.Stationary.keep_strict
#print axioms Kasumi.Buried.Stationary.strict_sum
#print axioms Kasumi.Buried.Stationary.component
