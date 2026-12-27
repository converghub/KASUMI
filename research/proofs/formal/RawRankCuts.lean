import RawRankRanks

/-! One change test is a closed interval, even in the presence of zero derivatives. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}

theorem polarity (x : ℝ) (P : List ℚ) (k : ℕ) :
    changes x (reals P)≤k ↔ changes 0 P≤k ∧
      (k<changes (-1) P → 0≤x) ∧ (k<changes 1 P → x≤0) := by
  have ho : changes 0 (reals P)=changes 0 P := by simpa using cast 0 P
  have hl := insert 0 x (reals P)
  rw [first,ho] at hl
  rcases lt_trichotomy x 0 with hx|hx|hx
  · have hm : changes x (reals P)=changes (-1) P := by
      rw [←first,same (y:=(-1:ℚ)) (Or.inl ⟨hx,by norm_num⟩),first]
      exact cast _ _
    rw [hm] at hl ⊢
    simp [hx.le,not_le.mpr hx]
    omega
  · simp [hx,ho]
  · have hm : changes x (reals P)=changes 1 P := by
      rw [←first,same (y:=(1:ℚ)) (Or.inr ⟨hx,by norm_num⟩),first]
      exact cast _ _
    rw [hm] at hl ⊢
    simp [hx.le,not_le.mpr hx]
    omega

abbrev Span := ℚ × ℚ

def restrictTo (I : Span) (P : List ℚ) (c : ℚ) (k : ℕ) : Span :=
  if k<changes 0 P then (1,0)
  else (if k<changes (-1) P then max I.1 (-c) else I.1,
        if k<changes 1 P then min I.2 (-c) else I.2)

theorem exact_cut (I : Span) (P : List ℚ) (c : ℚ) (x : ℝ) (k : ℕ) :
    x∈Fiber.interval (restrictTo I P c k) ↔
      x∈Fiber.interval I ∧ changes (x+(c:ℝ)) (reals P)≤k := by
  rw [polarity]
  unfold restrictTo
  split
  · rename_i h
    simp only [Fiber.interval,Set.mem_Icc,Rat.cast_one,Rat.cast_zero]
    exact iff_of_false (fun h₁ => not_le.mpr zero_lt_one (h₁.1.trans h₁.2))
      (fun h₁ => not_le.mpr h h₁.2.1)
  rename_i h
  have a : 0≤x+(c:ℝ) ↔ -(c:ℝ)≤x := by constructor <;> intro h₁ <;> linarith only [h₁]
  have b : x+(c:ℝ)≤0 ↔ x≤ -(c:ℝ) := by constructor <;> intro h₁ <;> linarith only [h₁]
  by_cases hl : k<changes (-1) P <;> by_cases hu : k<changes 1 P <;>
    simp [Fiber.interval,not_lt.mp h,hl,hu,max_le_iff,le_min_iff,a,b] <;> tauto

end Kasumi.RawRank
#print axioms Kasumi.RawRank.polarity
#print axioms Kasumi.RawRank.exact_cut
