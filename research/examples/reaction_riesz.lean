import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

/-! At a fixed time, prescribe work against probes in a real Hilbert
space. A test on all finite combinations characterizes existence with
a given norm bound. Uniqueness holds on the closed span, even if the
probes are dependent or have no density theorem. -/
noncomputable section
namespace Kasumi.Reaction
open scoped RealInnerProductSpace
open Submodule

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Tested (ψ : J → H) (L : J → ℝ) (C : ℝ) : Prop :=
  ∀ (u : J →₀ ℝ), |u.sum (fun j a => a * L j)| ≤ C * ‖u.sum (fun j a => a • ψ j)‖

theorem tested_of_moments {ψ : J → H} {L : J → ℝ} {a : H} {C : ℝ}
    (hn : ‖a‖ ≤ C) (he : ∀ j, ⟪a, ψ j⟫ = L j) : Tested ψ L C := by
  intro u
  have h := (abs_real_inner_le_norm a (u.sum fun j r => r • ψ j)).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  simpa only [Finsupp.sum,inner_sum,real_inner_smul_right,he] using h

/-- Agreement of the moments forces agreement on the closed probe space. -/
theorem moment_unique {ψ : J → H} {a b : H}
    (ha : a ∈ (span ℝ (Set.range ψ)).topologicalClosure)
    (hb : b ∈ (span ℝ (Set.range ψ)).topologicalClosure)
    (he : ∀ j, ⟪a, ψ j⟫ = ⟪b, ψ j⟫) : a = b := by
  let f : H →L[ℝ] ℝ := innerSL ℝ (a-b)
  have hk : span ℝ (Set.range ψ) ≤ LinearMap.ker f := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    change ⟪a-b, ψ j⟫ = 0
    rw [inner_sub_left,he,sub_self]
  have h := (span ℝ (Set.range ψ)).topologicalClosure_minimal hk
    (ContinuousLinearMap.isClosed_ker f) (Submodule.sub_mem _ ha hb)
  change ⟪a-b, a-b⟫ = 0 at h
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h)

/-- Boundedness on finite combinations ensures that all presentations
of the same probe assign the same stress work. -/
theorem moment_functional {ψ : J → H} {L : J → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (h : Tested ψ L C) :
    ∃ f : H →L[ℝ] ℝ, ‖f‖ ≤ C ∧ ∀ j, f (ψ j) = L j := by
  let P := Finsupp.linearCombination ℝ ψ
  let W := Finsupp.linearCombination ℝ L
  have bound (u : J →₀ ℝ) : ‖W u‖ ≤ C * ‖P u‖ := by
    simpa only [P,W,Finsupp.linearCombination_apply,Real.norm_eq_abs,smul_eq_mul] using h u
  obtain ⟨S,hS⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  have hs (x : LinearMap.range P) : P (S x) = x :=
    congrArg Subtype.val (show P.rangeRestrict (S x) = x from LinearMap.congr_fun hS x)
  let V := W.comp S
  have hv (x : LinearMap.range P) : ‖V x‖ ≤ C * ‖x‖ := by
    have hx := bound (S x)
    rw [hs] at hx
    exact hx
  obtain ⟨f,hf,hn⟩ := Real.exists_extension_norm_eq (LinearMap.range P) (V.mkContinuous C hv)
  have hw (u : J →₀ ℝ) : f (P u) = W u := by
    refine (hf (P.rangeRestrict u)).trans ?_
    change W (S (P.rangeRestrict u)) = W u
    have hx := bound (S (P.rangeRestrict u)-u)
    rw [map_sub P,hs,show (P.rangeRestrict u : H) = P u from rfl,sub_self,norm_zero,
      mul_zero] at hx
    exact sub_eq_zero.mp ((map_sub W _ _).symm.trans (norm_eq_zero.mp (le_antisymm hx (norm_nonneg _))))
  refine ⟨f,hn.le.trans (V.mkContinuous_norm_le hc hv),fun j => ?_⟩
  simpa only [P,W,Finsupp.linearCombination_single,one_smul] using hw (Finsupp.single j 1)

theorem representation [CompleteSpace H] (ψ : J → H) (L : J → ℝ) {C : ℝ} (hc : 0 ≤ C) :
    Tested ψ L C ↔ ∃! a : H, a ∈ (span ℝ (Set.range ψ)).topologicalClosure ∧
      ‖a‖ ≤ C ∧ ∀ j, ⟪a, ψ j⟫ = L j := by
  constructor
  · intro h
    obtain ⟨f,hn,hf⟩ := moment_functional hc h
    let V := (span ℝ (Set.range ψ)).topologicalClosure
    haveI : CompleteSpace V := (span ℝ (Set.range ψ)).isClosed_topologicalClosure.completeSpace_coe
    let b := (InnerProductSpace.toDual ℝ H).symm f
    let a := V.orthogonalProjection b
    have hb : ‖b‖ ≤ C := ((InnerProductSpace.toDual ℝ H).symm.norm_map f).le.trans hn
    have ha : ‖a‖ ≤ C := by
      exact (V.orthogonalProjection.le_opNorm b).trans
        ((mul_le_mul_of_nonneg_right V.orthogonalProjection_norm_le (norm_nonneg b)).trans
          ((one_mul ‖b‖).le.trans hb))
    have he (j : J) : ⟪(a : H), ψ j⟫ = L j := by
      have hm : ψ j ∈ V := (span ℝ (Set.range ψ)).le_topologicalClosure
        (subset_span (Set.mem_range_self j))
      have hx := orthogonalProjection_inner_eq_zero (K := V) b (ψ j) hm
      rw [inner_sub_left] at hx
      exact (sub_eq_zero.mp hx).symm.trans (InnerProductSpace.toDual_symm_apply.trans (hf j))
    refine ⟨a,⟨a.property,ha,he⟩,fun d hd => ?_⟩
    exact moment_unique (ψ := ψ) hd.1 a.property (fun j => (hd.2.2 j).trans (he j).symm)
  · rintro ⟨a,⟨_,ha,he⟩,_⟩
    exact tested_of_moments ha he

/-- Every other representative, including those outside the closed
probe space, has norm at least as large. -/
theorem moment_minimal [CompleteSpace H] {ψ : J → H} {a b : H}
    (ha : a ∈ (span ℝ (Set.range ψ)).topologicalClosure)
    (he : ∀ j, ⟪a, ψ j⟫ = ⟪b, ψ j⟫) : ‖a‖ ≤ ‖b‖ := by
  have ht := tested_of_moments (a := b) (ψ := ψ) (L := fun j => ⟪a, ψ j⟫)
    le_rfl (fun j => (he j).symm)
  obtain ⟨v,⟨hv,hn,hm⟩,_⟩ := (representation ψ _ (norm_nonneg b)).mp ht
  exact (congrArg norm (moment_unique hv ha hm)).symm.le.trans hn

end Kasumi.Reaction
end
#print axioms Kasumi.Reaction.tested_of_moments
#print axioms Kasumi.Reaction.moment_unique
#print axioms Kasumi.Reaction.moment_functional
#print axioms Kasumi.Reaction.representation
#print axioms Kasumi.Reaction.moment_minimal
