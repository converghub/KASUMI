import HermiteClosed

noncomputable section
namespace Kasumi.Buried.Hermite
open scoped ComplexConjugate
open Set
variable {a : Range} {N : ℕ} {s ε : ℝ} {R : ℕ → ℝ} {v : ℕ → ℝ}
  {x y c d r : ℝ}

def left (a : Range) (N : ℕ) (s ε : ℝ) (R : ℕ → ℝ) :=
  max (floorP a N) (computed a N s R N-ε/slope a N s)
def right (a : Range) (N : ℕ) (s ε : ℝ) (R : ℕ → ℝ) :=
  min (ceilingP a N) (computed a N s R N+ε/slope a N s)

theorem restrict (hn : 0 < N) (hs : 0 ≤ s) :
    Slice a N s ε R c ↔
      c ∈ Icc (left a N s ε R) (right a N s ε R) ∧ Feasible a N (put N (computed a N s R) c) := by
  have h := scale_pos (a:=a) hn hs
  rw [Slice,mul_comm,←le_div_iff₀ h,abs_le,left,right,mem_Icc,mem_Icc,max_le_iff,le_min_iff]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,hf⟩
    exact ⟨⟨⟨h₁,by linarith only [h₃]⟩,⟨h₂,by linarith only [h₄]⟩⟩,hf⟩
  rintro ⟨⟨⟨h₁,h₃⟩,⟨h₂,h₄⟩⟩,hf⟩
  exact ⟨⟨h₁,h₂⟩,⟨by linarith only [h₃],by linarith only [h₄]⟩,hf⟩

theorem between {w : ℝ} (hc : Feasible a N (put N v c)) (hd : Feasible a N (put N v d))
    (hw : w ∈ Icc c d) : Feasible a N (put N v w) := by
  rcases (hw.1.trans hw.2).eq_or_lt with he|he
  · rwa [←hw.1.antisymm (hw.2.trans_eq he.symm)]
  let r := (w-c)/(d-c)
  have hp := sub_pos.mpr he
  have hr : r ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hw.1) hp.le,
      (div_le_one hp).mpr (sub_le_sub_right hw.2 _)⟩
  have hm : mix r c d = w := by
    unfold mix r
    field_simp
    ring
  exact hm ▸ feasible_mix hc hd hr

theorem interval_of_inputs (hn : 0 < N) (hs : 0 ≤ s)
    (h : ∃ x, Slice a N s ε R x) :
    ∃ l u, l ≤ u ∧ ∀ x, Slice a N s ε R x ↔ x ∈ Icc l u := by
  have he : {x | Slice a N s ε R x}.Nonempty := h
  obtain ⟨l,hl,h₁⟩ := compact_slice.exists_isLeast he
  obtain ⟨u,hu,h₂⟩ := compact_slice.exists_isGreatest he
  obtain ⟨hl',hfl⟩ := (restrict hn hs).mp (show Slice a N s ε R l from hl)
  obtain ⟨hu',hfu⟩ := (restrict hn hs).mp (show Slice a N s ε R u from hu)
  refine ⟨l,u,h₁ hu,fun x => ⟨fun hx => ⟨h₁ hx,h₂ hx⟩,fun hx => ?_⟩⟩
  exact (restrict hn hs).mpr ⟨⟨hl'.1.trans hx.1,hx.2.trans hu'.2⟩,between hfl hfu hx⟩

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.restrict
#print axioms Kasumi.Buried.Hermite.between
#print axioms Kasumi.Buried.Hermite.interval_of_inputs
