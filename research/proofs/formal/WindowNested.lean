import WindowCubic

/-! Two narrow readings inside one broad window. The middle pressure
can always occupy the narrowest window. The next slot is decisive. -/
namespace Kasumi.Window
open RawRank Buried Buried.Hermite PressureScan Condition Condition.RealCenter Fiber
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {A : Train pairRange} {w k : ℚ} {p q r x y z c u K : ℝ}

def nested (w : ℚ) : List Span := [(4,6),(5-w,5+w),(2,8)]

theorem sound_nested (hw : 1≤w) : Sound (nested w) := by
  simp only [nested,Sound,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true]
  constructor
  · norm_num
  constructor <;> linarith

theorem needs_two (hw : w∈Set.Icc (1:ℚ) 2)
    (h : Compatible [5+x,5+y,5+z] (nested w)) : -(w:ℝ)≤x ∨ z≤(w:ℝ) := by
  have hk := enough_places (sound_nested hw.1) h (5-w,5+w) (by simp [nested])
    (5-w,5+w) (by simp [nested]) (by dsimp;linarith only [hw.1])
  have h₁ : 5-w ≤ 4 := by linarith only [hw.1]
  have h₂ : 6 ≤ 5+w := by linarith only [hw.1]
  have h₃ : ¬ 5-w ≤ 2 := by linarith only [hw.2]
  by_contra! hc
  have h₄ : ¬ (5:ℝ)-w ≤ 5+x := by linarith only [hc.1]
  have h₅ : ¬ 5+z ≤ (5:ℝ)+w := by linarith only [hc.2]
  simp only [nested,contained,fills,List.filter_cons,List.filter_nil,decide_eq_true_eq,
    h₁,h₂,h₃,h₄,h₅,Rat.cast_sub,Rat.cast_add,Rat.cast_ofNat,le_refl,
    false_and,and_false,true_and,if_false,if_true,List.length_cons,List.length_nil] at hk
  split at hk <;> simp at hk

theorem two_suffice (hw : 1≤w) (hx : x∈Set.Icc (-2:ℝ) (-1))
    (hy : y∈Set.Icc (-1:ℝ) 1) (hz : z∈Set.Icc (1:ℝ) 2)
    (hh : -(w:ℝ)≤x ∨ z≤(w:ℝ)) : Compatible [5+x,5+y,5+z] (nested w) := by
  have hp : (1:ℝ)≤w := by exact_mod_cast hw
  rcases hh with h|h
  · refine ⟨[5+y,5+x,5+z],List.Perm.swap ..,?_⟩
    simp [Places,nested,RawRank.Inside,Fiber.interval]
    constructor <;> repeat first | constructor | linarith [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]
  refine ⟨[5+y,5+z,5+x],?_,?_⟩
  · exact (List.Perm.cons _ (List.Perm.swap ..)).trans (List.Perm.swap ..)
  simp [Places,nested,RawRank.Inside,Fiber.interval]
  constructor <;> repeat first | constructor | linarith [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]

end Kasumi.Window
#print axioms Kasumi.Window.sound_nested
#print axioms Kasumi.Window.needs_two
#print axioms Kasumi.Window.two_suffice
