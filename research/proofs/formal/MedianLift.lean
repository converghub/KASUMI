import MedianWitness

/-! Embedding the normalized indistinguishable triples into any nondegenerate admissible pressure band preserves the two moment identities. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Median
open Set Optic
variable {l t r d u v w x y z a b c s q h B : ℝ} {m j i : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}

variable {A : Range}

def inflate (A : Range) (x : ℝ) := A.lo+(A.hi-A.lo)*x

theorem inflate_admits (A : Range) (hx : x∈Icc (0:ℝ) 1) : Admits A (inflate A x) := by
  have hd := sub_nonneg.mpr A.valid
  exact ⟨le_add_of_nonneg_right (mul_nonneg hd hx.1),by
    unfold inflate
    linarith only [mul_le_mul_of_nonneg_left hx.2 hd]⟩

theorem inflate_unit (ha : A.lo<A.hi) (x : ℝ) : percent A (inflate A x)=x := by
  rw [percent,inflate,add_sub_cancel_left,mul_div_cancel_left₀ _ (sub_pos.mpr ha).ne']

def embed (A : Range) (U : List ℝ) (hu : ∀ x∈U, x∈Icc (0:ℝ) 1) : Train A where
  points := U.map (inflate A)
  valid := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact inflate_admits A (hu x hx)

theorem embedded (ha : A.lo<A.hi) (hu : ∀ x∈U, x∈Icc (0:ℝ) 1) :
    Lobe.units (embed A U hu)=U := by
  simp [Lobe.units,embed,List.map_map,Function.comp_def,inflate_unit ha]

theorem first_valid (h₀ : 0≤q) (h₁ : q≤1/2) : ∀ x∈first q, x∈Icc (0:ℝ) 1 := by
  simp [first]
  repeat' apply And.intro
  all_goals linarith only [h₀,h₁]

theorem second_valid (h₀ : 0≤q) (h₁ : q≤1/2) : ∀ x∈second q, x∈Icc (0:ℝ) 1 := by
  simp [second]
  repeat' apply And.intro
  all_goals linarith only [h₀,h₁]

theorem matched (A : Range) (h₀ : 0≤q) (h₁ : q≤1/2) :
    Matches 2 (embed A (first q) (first_valid h₀ h₁))
      (embed A (second q) (second_valid h₀ h₁)) := by
  intro i hi
  interval_cases i <;> simp [embed,first,second,powers,testSum,inflate] <;> ring

end Kasumi.Buried.Moment.Higher.Median
#print axioms Kasumi.Buried.Moment.Higher.Median.inflate_admits
#print axioms Kasumi.Buried.Moment.Higher.Median.inflate_unit
#print axioms Kasumi.Buried.Moment.Higher.Median.embedded
#print axioms Kasumi.Buried.Moment.Higher.Median.first_valid
#print axioms Kasumi.Buried.Moment.Higher.Median.second_valid
#print axioms Kasumi.Buried.Moment.Higher.Median.matched
