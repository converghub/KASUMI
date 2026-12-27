import BoxFibers

/-! The total can be changed to any other admissible value without increasing either response by more than the absolute load change. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

variable (H : Range P a b)

variable (hf : ConvexResponse F G) (hc : ContinuousOn F (Ioi 1)) (hl : Gentle F)

theorem up_bound (ht : t≤s) (hq : q∈Icc (0:ℝ) 1) (hxy : x≤y) (hd : y-x≤s-t) :
    |x-y|≤|t-s| ∧ |(q*t-x)-(q*s-y)|≤|t-s| := by
  have h₁ := mul_le_mul_of_nonneg_left hq.2 (sub_nonneg.mpr ht)
  have h₂ := mul_nonneg hq.1 (sub_nonneg.mpr ht)
  rw [abs_of_nonpos (sub_nonpos.mpr ht),abs_of_nonpos (sub_nonpos.mpr hxy),abs_le]
  exact ⟨by linarith only [hd],by linarith only [h₁,hxy],by linarith only [h₂,hd]⟩

include H hf hc hl
theorem reaches (hs : s∈Icc a b) (hq : q∈Icc (0:ℝ) 1) :
    Reach (Domain P a b) List.sum (total F) q s := by
  intro X hX
  have h₁ := (values H hf hc hX.2).1.encloses X ⟨hX,rfl⟩
  have hv := (values H hf hc hs).2
  rcases le_total X.sum s with h|h
  · obtain ⟨_,hb,hc',_⟩ := bands H hl hX.2 hs h
    have he := (feasible (values H hf hc hs).1)
    obtain ⟨Y,hY,hy⟩ := hv (max (total F X) (sectionValues F P s).lo)
      ⟨le_max_right _ _,max_le (h₁.2.trans hc') he⟩
    refine ⟨Y,hY,up_bound h hq (hy.symm ▸ le_max_left _ _) ?_⟩
    rw [hy,sub_le_iff_le_add]
    exact max_le (by linarith only [h]) (by linarith only [hb,h₁.1])
  obtain ⟨ha,_,_,hd⟩ := bands H hl hs hX.2 h
  have he := (feasible (values H hf hc hs).1)
  obtain ⟨Y,hY,hy⟩ := hv (min (total F X) (sectionValues F P s).hi)
    ⟨le_min (ha.trans h₁.1) he,min_le_right _ _⟩
  refine ⟨Y,hY,?_⟩
  rw [abs_sub_comm (X.sum),abs_sub_comm (total F X),abs_sub_comm (q*X.sum-_)]
  apply up_bound h hq (hy.symm ▸ min_le_left _ _)
  rw [hy,sub_le_comm]
  exact le_min (by linarith only [h]) (by linarith only [hd,h₁.2])

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.up_bound
#print axioms Kasumi.PressureBox.reaches
