import ImpactConeRows

/-! Exact meaning of the two enclosures. Interpolation is independent by row. No common underlying constitutive parameter is inferred from this product of intervals. -/
noncomputable section
namespace Kasumi.Impact.Cone
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J L : Type} [Fintype I]

variable [Fintype J] {lo hi A : J → I → K} {y r : I → K} {x d : J → K}


theorem interpolate {a b c e : K} (hce : c ≤ e) (ha : a ≤ e) (hb : c ≤ b) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ a+t*(b-a) ≤ e ∧ c ≤ a+t*(b-a) := by
  rcases le_or_gt c a with h|h
  · exact ⟨0,le_rfl,zero_le_one,by simpa only [zero_mul,add_zero] using ha,
      by simpa only [zero_mul,add_zero] using h⟩
  have hp := sub_pos.mpr (h.trans_le hb)
  refine ⟨(c-a)/(b-a),div_nonneg (sub_nonneg.mpr h.le) hp.le,
    (div_le_one hp).mpr (sub_le_sub_right hb _),?_⟩
  rw [div_mul_cancel₀ _ hp.ne',add_sub_cancel]
  exact ⟨hce,le_rfl⟩

omit [Fintype I] in
theorem realize (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i)
    (hw : Within lo hi y r x) :
    ∃ A, Between lo hi A ∧ Observes A y r x := by
  choose t ht hu he using (fun i => interpolate
    (show y i-r i ≤ y i+r i by linarith only [hr i]) (hw i).1 (hw i).2)
  let A := fun j i => lo j i+t i*(hi j i-lo j i)
  refine ⟨A,fun j i => ?_,diagonal.mp (fun i => ?_)⟩
  · have hh := sub_nonneg.mpr (hle j i)
    refine ⟨le_add_of_nonneg_right (mul_nonneg (ht i) hh),?_⟩
    change lo j i+t i*(hi j i-lo j i) ≤ hi j i
    linarith only [mul_le_mul_of_nonneg_right (hu i) hh]
  have hs : act univ A x i =
      act univ lo x i+t i*(act univ hi x i-act univ lo x i) := by
    simp only [A,act,mul_add,sum_add_distrib,←sum_sub_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [hs]
  exact he i

omit [Fintype I] in
theorem existence (hle : ∀ j i, lo j i ≤ hi j i) (hr : ∀ i, 0 ≤ r i) :
    Outer lo hi y r d ↔ ∃ x, Pattern d x ∧ ∃ A, Between lo hi A ∧ Observes A y r x := by
  rw [outer_iff]
  exact exists_congr fun _ => and_congr_right fun hx =>
    ⟨realize hle hr,fun ⟨_,hm,hw⟩ => (sandwich hm hx).2 hw⟩

omit [Fintype I] in
theorem robust (hle : ∀ j i, lo j i ≤ hi j i) :
    Outer hi lo y r d ↔ ∃ x, Pattern d x ∧ ∀ A, Between lo hi A → Observes A y r x := by
  rw [outer_iff]
  refine exists_congr fun _ => and_congr_right fun hx => ⟨fun h _ ha =>
    (sandwich ha hx).1 h,fun h i => ?_⟩
  exact ⟨(diagonal.mpr (h hi (fun j k => ⟨hle j k,le_rfl⟩)) i).1,
    (diagonal.mpr (h lo (fun j k => ⟨le_rfl,hle j k⟩)) i).2⟩

end Kasumi.Impact.Cone
#print axioms Kasumi.Impact.Cone.interpolate
#print axioms Kasumi.Impact.Cone.realize
#print axioms Kasumi.Impact.Cone.existence
#print axioms Kasumi.Impact.Cone.robust
