import BoxWalk

/-! The sweep invariant tracks the exact affine continuation plus all unprocessed hinges. Ties, flat segments and zero-width individual intervals are allowed. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}
variable {T : Jumps ℝ} {m₀ c₀ lo hi : ℝ} {k : ℝ × ℝ}


theorem waiting (h : ∀ v∈T, x≤v.1) : after T x=0 := by
  unfold after
  apply List.sum_eq_zero
  intro w hw
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
  rw [hinge,max_eq_right (sub_nonpos.mpr (h _ hk)),mul_zero]

theorem clipped (hp : Sequence (k::T) lo hi) (hx : x≤k.1) : after (k::T) x=0 := by
  have ht := (List.pairwise_cons.mp hp.2.2).1
  apply waiting
  intro v hv
  rcases List.mem_cons.mp hv with rfl|hv
  · exact hx
  exact hx.trans (ht v hv)

theorem moved (h : k.1≤x) (T : Jumps ℝ) (c m : ℝ) :
    c+m*x+after (k::T) x=(c-k.2*k.1)+(m+k.2)*x+after T x := by
  rw [after,List.map_cons,List.sum_cons,hinge,max_eq_left (sub_nonneg.mpr h),after]
  ring

theorem walk_valid (hs : Sequence T lo hi) (h₁ : c₀+m₀*lo+after T lo≤s)
    (h₂ : s≤c₀+m₀*hi+after T hi) :
    sweep s T c₀ m₀ lo ∈ Icc lo hi ∧
    c₀+m₀*sweep s T c₀ m₀ lo+after T (sweep s T c₀ m₀ lo)=s := by
  induction T generalizing lo c₀ m₀ with
  | nil =>
    simp only [sweep,after,List.map_nil,List.sum_nil,add_zero] at h₁ h₂ ⊢
    exact root_cross hs.1 h₁ h₂
  | cons k T ih =>
    have hk := hs.2.1 k List.mem_cons_self
    rw [sweep]
    split
    · rename_i ha
      rw [clipped hs hk.1,add_zero] at h₁
      obtain ⟨⟨hl,hu⟩,he⟩ := root_cross hk.1 h₁ ha
      rw [clipped hs hu,add_zero]
      exact ⟨⟨hl,hu.trans hk.2⟩,he⟩
    rename_i ha
    have ht := List.pairwise_cons.mp hs.2.2
    have hn : Sequence T k.1 hi := ⟨hk.2,fun v hv => ⟨ht.1 v hv,
      (hs.2.1 v (List.mem_cons_of_mem k hv)).2⟩,ht.2⟩
    have hw := (moved (k:=k) le_rfl T c₀ m₀)
    rw [clipped hs le_rfl,add_zero] at hw
    rw [moved hk.2] at h₂
    obtain ⟨⟨hl,hu⟩,he⟩ := ih hn (hw.symm.trans_le (not_le.mp ha).le) h₂
    rw [moved hl]
    exact ⟨⟨hk.1.trans hl,hu⟩,he⟩

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.waiting
#print axioms Kasumi.PressureBox.clipped
#print axioms Kasumi.PressureBox.moved
#print axioms Kasumi.PressureBox.walk_valid
