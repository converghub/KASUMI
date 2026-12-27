import RawRankDominance

/-! Matching unidentified pressures against intervals with equally ordered endpoints. Repeated roots, isolated products and ties are allowed. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}

variable {B : List Span}

theorem perm_sorted (U : List ℝ) : ∃ V : List ℝ, V.Perm U ∧ V.Pairwise (·≤·) := by
  let cmp := fun a b : ℝ => decide (a≤b)
  have ht : ∀ x y z, cmp x y=true → cmp y z=true → cmp x z=true := by
    simp only [cmp,decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have ht' : ∀ x y, (cmp x y || cmp y x)=true := by
    simpa only [cmp,Bool.or_eq_true,decide_eq_true_eq] using (le_total (α:=ℝ))
  refine ⟨_,List.mergeSort_perm U cmp,?_⟩
  simpa [cmp] using List.sorted_mergeSort ht ht' U

theorem matching (hc : Chain B) (he : U.length=B.length) :
    (∀ c∈cuts B, Accept U c) ↔ Compatible U B := by
  constructor
  · intro h
    obtain ⟨V,hp,hs⟩ := perm_sorted U
    exact ⟨V,hp,(positions hs (hp.length_eq.trans he)).mp
      (fun c hc => (accept_perm hp c).mpr (h c hc))⟩
  rintro ⟨V,hp,hs⟩ c h
  exact (accept_perm hp c).mp (ordered_cuts hc hs c h)

theorem exact_matching (ha : Pinned o A x) (hi : x∈Fiber.interval (limitsQ o))
    (hc : Chain B) (he : o.n=B.length) :
    (∀ b∈evidence o (cuts B), Holds b x) ↔ Compatible A.points B := by
  rw [evidence,List.forall_mem_singleton,span_holds,bundle,pack_exact ha,
    and_iff_right hi,matching hc (ha.1.trans he)]

end Kasumi.RawRank
#print axioms Kasumi.RawRank.perm_sorted
#print axioms Kasumi.RawRank.matching
#print axioms Kasumi.RawRank.exact_matching
