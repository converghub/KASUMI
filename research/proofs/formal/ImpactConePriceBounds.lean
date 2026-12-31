import ImpactConePriceWeights

/-! Sharp upper tests for interval measurements. Feasibility is needed for the converse. Strict exclusion of the terminal level can be certified even with zero gap in the observation bound. -/
noncomputable section
namespace Kasumi.Impact.Cone.Price
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]

variable {lo hi : J → I → K} {y r w : I → K} {u d x z : J → K} {t B : K}


theorem upper_iff (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i)
    (hd : ∀ j, 0 ≤ d j) (h : Outer lo hi y r d) :
    (∀ x, Pattern d x → Within lo hi y r x → pair u x ≤ B) ↔
      ∃ w, (∀ j, u j ≤ cost lo hi w j) ∧ cap y r w ≤ B := by
  constructor
  · intro hb
    obtain ⟨v,hv,ha⟩ := (raw_upper_iff (u:=u) (B:=B) hd h).mp
      (fun x hx he => hb x hx (rows_iff.mp he))
    exact ⟨compress v,compress_supports hle hv,(compress_cap hr hv.1).trans ha⟩
  rintro ⟨w,hw,hb⟩ x hx he
  exact (bound hle (fun j => (hx j).1) he hw).trans hb

theorem strict_upper_iff (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i)
    (hd : ∀ j, 0 ≤ d j) (h : Outer lo hi y r d) :
    (∀ x, Pattern d x → Within lo hi y r x → pair u x < B) ↔
      ∃ w, (∀ j, u j ≤ cost lo hi w j) ∧ cap y r w ≤ B ∧
        cap y r w < B + ∑ j, d j*(cost lo hi w j-u j) := by
  constructor
  · intro hb
    obtain ⟨v,hv,ha,hc⟩ := (raw_strict_iff (u:=u) (B:=B) hd h).mp
      (fun x hx he => hb x hx (rows_iff.mp he))
    have hw := compress_cap (y:=y) hr hv.1
    refine ⟨compress v,compress_supports hle hv,hw.trans ha,(hw.trans_lt hc).trans_le ?_⟩
    exact add_le_add_left (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (sub_le_sub_right (compress_cost hle hv.1 j) _) (hd j)) _
  rintro ⟨w,hw,hb,hc⟩ x hx he
  apply (raw_strict_iff hd h).mpr _ x hx (rows_iff.mpr he)
  refine ⟨expand w,expand_supports hle hw,?_⟩
  simp only [expand_cap,shifted,expand_cost hle]
  exact ⟨hb,hc⟩

theorem unbounded_iff (h : Outer lo hi y r d) :
    (∀ B, ∃ x, Pattern d x ∧ Within lo hi y r x ∧ B < pair u x) ↔
      ∃ z, (∀ j, 0 ≤ z j) ∧ Within lo hi 0 0 z ∧ 0 < pair u z := by
  have he : rhs (0 : I → K) 0 = 0 := by funext k; simp [rhs]
  have ha := raw_unbounded_iff (u:=u) h
  simp only [Ray,Rows,rows_iff,←he] at ha
  exact ha

end Kasumi.Impact.Cone.Price
#print axioms Kasumi.Impact.Cone.Price.upper_iff
#print axioms Kasumi.Impact.Cone.Price.strict_upper_iff
#print axioms Kasumi.Impact.Cone.Price.unbounded_iff
