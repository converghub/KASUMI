import BoxSegments

/-! Exact, attainable and 1-Lipschitz boundary curves for every admissible pressure total. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

def sectionValues (F : K → K) (P : List (Span K)) (s : K) : Span K :=
  ⟨total F (flat P s),total F (pack P s)⟩

structure Range (P : List (Span ℝ)) (a b : ℝ) : Prop where
  sound : Sound P
  regular : Regular P
  order : Ordered P
  low : base P≤a
  high : b≤top P
  nonempty : a≤b

variable (H : Range P a b)

include H
theorem interval (hs : s∈Icc a b) : s∈Icc (base P) (top P) :=
  ⟨H.low.trans hs.1,hs.2.trans H.high⟩

theorem both (hs : s∈Icc a b) : flat P s∈fiber (Domain P a b) List.sum s ∧
    pack P s∈fiber (Domain P a b) List.sum s := by
  obtain ⟨hx,ex⟩ := achieved H.regular (interval H hs)
  obtain ⟨hy,ey⟩ := packed H.regular (interval H hs)
  exact ⟨⟨⟨hx,ex.symm ▸ hs⟩,ex⟩,⟨⟨hy,ey.symm ▸ hs⟩,ey⟩⟩

theorem values (hf : ConvexResponse F G) (hc : ContinuousOn F (Ioi 1)) (hs : s∈Icc a b) :
    Filled (Domain P a b) List.sum (total F) s (sectionValues F P s) := by
  obtain ⟨hx,hy⟩ := both H hs
  refine ⟨⟨⟨_,hx,rfl⟩,⟨_,hy,rfl⟩,?_⟩,?_⟩
  · rintro X ⟨⟨hX,_⟩,rfl⟩
    exact ⟨flat_minimum hf H.sound hX,pack_maximum hf H.sound H.order hX⟩
  intro y h
  have hh := link (t:=0) hx.1.1 hy.1.1
  have hi := intermediate_value_Icc zero_le_one (smooth_path hc H.sound hx.1.1 hy.1.1)
  rw [hh.1,hh.2.1] at hi
  obtain ⟨t,ht,he⟩ := hi h
  have hl := link (t:=t) hx.1.1 hy.1.1
  have hs' := hl.2.2.1
  rw [hx.2,hy.2,blend] at hs'
  have hr : (path (flat P s) (pack P s) t).sum=s := by rw [hs'];ring
  exact ⟨_,⟨⟨hl.2.2.2 ht,hr.symm ▸ hs⟩,hr⟩,he⟩

theorem bands (hf : Gentle F) (hx : x∈Icc a b) (hy : y∈Icc a b) (hh : x≤y) :
    (sectionValues F P x).lo≤(sectionValues F P y).lo ∧
    (sectionValues F P y).lo-(sectionValues F P x).lo≤y-x ∧
    (sectionValues F P x).hi≤(sectionValues F P y).hi ∧
    (sectionValues F P y).hi-(sectionValues F P x).hi≤y-x := by
  obtain ⟨xl,xh⟩ := both H hx
  obtain ⟨yl,yh⟩ := both H hy
  have h₁ := ordered_sum hf (domain_above H.sound xl.1.1)
    (nested_level H.regular (interval H hx) (interval H hy) hh)
  have h₂ := ordered_sum hf (domain_above H.sound xh.1.1) (nested P hh)
  rw [xl.2,yl.2] at h₁
  rw [xh.2,yh.2] at h₂
  exact ⟨h₁.1,h₁.2,h₂⟩

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.interval
#print axioms Kasumi.PressureBox.both
#print axioms Kasumi.PressureBox.values
#print axioms Kasumi.PressureBox.bands
