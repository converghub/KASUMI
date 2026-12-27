import MedianHeatFibers

/-! Any permutation-invariant decision problem with arbitrary output space has the same attainable guarantees with one median or all three bounded readings. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
theorem arranged_pair (h : x≤y) : ∃ l r, l≤Median.middle x y z ∧ Median.middle x y z≤r ∧
    List.Perm [l,Median.middle x y z,r] [x,y,z] := by
  rcases le_total y z with ht|ht
  · rw [middle_ordered h ht]
    exact ⟨x,z,h,ht,.refl _⟩
  rw [Median.middle,max_eq_right h,min_eq_left h,min_eq_right (max_le h ht)]
  rcases le_total x z with hu|hu
  · rw [max_eq_right hu]
    exact ⟨x,y,hu,ht,.cons _ (.swap _ _ _)⟩
  rw [max_eq_left hu]
  exact ⟨z,y,hu,h,(List.Perm.swap _ _ [y]).trans (.cons _ (.swap _ _ _))⟩

theorem arranged (x y z : ℝ) : ∃ l r, l≤Median.middle x y z ∧ Median.middle x y z≤r ∧
    List.Perm [l,Median.middle x y z,r] [x,y,z] := by
  rcases le_total x y with h|h
  · exact arranged_pair h
  obtain ⟨l,r,h₁,h₂,h₃⟩ := arranged_pair (z:=z) h
  rw [show Median.middle x y z=Median.middle y x z by rw [Median.middle,Median.middle,max_comm x y,min_comm x y]]
  exact ⟨l,r,h₁,h₂,h₃.trans (.swap _ _ _)⟩

theorem trace (hu : Carries d U v) :
    ∃ x t z, Trace (powers U 1) (powers U 2) d v x t z ∧ List.Perm [x,t,z] U := by
  obtain ⟨hl,hx,hv⟩ := hu
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hl
  obtain ⟨x,z,h₁,h₂,he⟩ := arranged a b c
  refine ⟨x,Median.middle a b c,z,⟨(hx x (he.mem_iff.mp (by simp))).1,h₁,h₂,
    (hx z (he.mem_iff.mp (by simp))).2,?_,?_,hv⟩,he⟩
  · simpa [powers,testSum,add_assoc] using he.sum_eq
  simpa [powers,testSum,add_assoc] using (he.map (fun x => x^2)).sum_eq

theorem decision_equivalence {Y : Type*} (P : List ℝ → Y → Prop)
    (hp : ∀ X Z, List.Perm X Z → ∀ r, P X r → P Z r) (d : ℝ) :
    (∃ F : ℝ → ℝ → List ℝ → Y, ∀ (X V : List ℝ), X.length=3 → Lobe.measured d X V →
        P X (F (powers X 1) (powers X 2) V)) ↔
    (∃ G : ℝ → ℝ → ℝ → Y, ∀ X v, Carries d X v →
        P X (G (powers X 1) (powers X 2) v)) := by
  constructor
  · rintro ⟨F,hF⟩
    refine ⟨fun a e v => F a e (synthetic a e d v),fun X v he => ?_⟩
    obtain ⟨x,t,z,h,hz⟩ := trace he
    have hf := hF [x,t,z] _ rfl (simulate h)
    rw [show powers [x,t,z] 1=powers X 1 from (hz.map (fun x => x^1)).sum_eq,
      show powers [x,t,z] 2=powers X 2 from (hz.map (fun x => x^2)).sum_eq] at hf
    exact hp _ _ hz _ hf
  rintro ⟨G,hG⟩
  exact ⟨fun a e V => G a e (middleOf V),fun X V hl he => hG X _ (Median.compress hl he)⟩

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.arranged_pair
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.arranged
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.trace
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.decision_equivalence
