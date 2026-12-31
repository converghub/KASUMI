import ImpactAtlasEstimate

/-! A smooth interior observer can approach the joint optimal sign even on exposed surfaces with no volume. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

variable {A : Set X}

theorem local_mask {K : Set X} (ha : IsOpen A) (hk : IsCompact K) (hs : K ⊆ A) :
    ∃ φ, Mask φ ∧ tsupport φ ⊆ A ∧ ∀ x ∈ K, φ x = 1 := by
  obtain ⟨L,hl,hkl,hla⟩ := exists_compact_between hk ha hs
  obtain ⟨φ,hp,hr,he,hf⟩ := exists_msmooth_support_eq_eq_one_iff
    (modelWithCornersSelf ℝ X) isOpen_interior hk.isClosed hkl
  have he' : Function.support φ ⊆ L := he.subset.trans interior_subset
  refine ⟨φ,⟨hp.contDiff.of_le (by norm_num),fun x => ?_⟩,
    (closure_minimal he' hl.isClosed).trans hla,fun x hx => (hf x).mp hx⟩
  obtain ⟨hx,hy⟩ := hr (mem_range_self (f := φ) x)
  exact (abs_of_nonneg hx).trans_le hy

theorem local_sequence (ha : IsOpen A) :
    ∃ v : ℕ → Scalar, (∀ n, Mask (v n) ∧ tsupport (v n) ⊆ A) ∧
      ∀ x ∈ A, ∀ᶠ n in atTop, v n x = 1 := by
  letI : LocallyCompactSpace A := ha.locallyCompactSpace
  obtain ⟨K,hk,he⟩ := (isSigmaCompact_iff_sigmaCompactSpace (s := A)).mpr inferInstance
  let L := fun n : ℕ => ⋃ i ∈ Finset.Iic n, K i
  have hn (n : ℕ) : IsCompact (L n) := (Finset.Iic n).isCompact_biUnion fun i _ => hk i
  have hs (n : ℕ) : L n ⊆ A :=
    iUnion₂_subset fun i _ => (subset_iUnion K i).trans he.subset
  choose v hv ht hx using fun n => local_mask ha (hn n) (hs n)
  refine ⟨v,fun n => ⟨hv n,ht n⟩,?_⟩
  intro x h
  obtain ⟨j,hj⟩ := mem_iUnion.mp (he.superset h)
  filter_upwards [eventually_ge_atTop j] with n h'
  exact hx n x (mem_iUnion₂.mpr ⟨j,Finset.mem_Iic.mpr h',hj⟩)

variable {α : Type} {p : Patch α} {V : α → Scalar} {F : Edge α → ℝ}

theorem localized_masks (ha : IsOpen A) (hv : Every (fun a => Nice (V a)) p)
    (hf : RegularFaces F p) :
    ∃ u : ℕ → Scalar, (∀ n, Mask (u n) ∧ tsupport (u n) ⊆ A) ∧ Aligned p A V F u := by
  obtain ⟨v,hv',he⟩ := local_sequence ha
  obtain ⟨w,hw,hd⟩ := polar_sequence (A := A) hv hf
  refine ⟨fun n => v n * w n,fun n => ⟨⟨(hv' n).1.smooth.mul (hw n).smooth,?_⟩,
    tsupport_mul_subset_left.trans (hv' n).2⟩,aligned_transfer hd (Subset.refl A) ?_⟩
  · intro x
    change |v n x * w n x| ≤ 1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((hw n).bound x)).trans ((hv' n).1.bound x)
  intro x hx
  filter_upwards [he x hx] with n e
  simp [e]

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.local_mask
#print axioms Kasumi.Impact.Atlas.local_sequence
#print axioms Kasumi.Impact.Atlas.localized_masks
