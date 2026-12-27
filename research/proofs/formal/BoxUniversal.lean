import BoxRateBound

/-! The least multiplier for each fixed nondegenerate pressure range and the best universal constant. Two equal-width pressure instruments plus one aggregate suffice for the lower bound. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

variable {l v : ℝ}


variable (H : Range P a b) (hi : inside l v P) (hl : 1<l) (hv : l≤v)

variable (A : Wedge l v t d)

theorem strong_edge (hl : 1<l) :
    ∃ v, l<v ∧ Speed l v=1-slope l := by
  have hp := (strict_slope hl).1
  obtain ⟨z,hz⟩ := exists_gt (max l (16/slope l))
  have hv := lt_of_le_of_lt (le_max_left _ _) hz
  have hg := (div_lt_iff₀ hp).mp (lt_of_le_of_lt (le_max_right _ _) hz)
  have hh : z<(z+3)^2 := by nlinarith only [hv,hl]
  have hs : 16/(z+3)^2≤slope l := by
    rw [div_le_iff₀ (by linarith only [hl,hv,hh] : 0<(z+3)^2)]
    linarith only [hg,mul_lt_mul_of_pos_right hh hp]
  exact ⟨z,hv,min_eq_right (sub_le_sub_left hs 1)⟩

theorem weak_edge (hw : 0<w) : ∃ l, 1<l ∧ slope l<w := by
  let d := min 1 w
  have hd : 0<d := lt_min zero_lt_one hw
  have hd₁ : d≤1 := min_le_left _ _
  refine ⟨1+d,by linarith only [hd],lt_of_lt_of_le ?_ (min_le_right 1 w)⟩
  change 1-16/(1+d+3)^2<d
  rw [sub_lt_comm,lt_div_iff₀ (by positivity : 0<(1+d+3)^2)]
  have h₁ := mul_nonneg (sq_nonneg d) hd.le
  nlinarith only [hd,h₁,sq_nonneg d,hd₁]

theorem cannot_improve (hc : c<4/3) (hw : 0<w) :
    ∃ l v t d, t<w ∧ Wedge l v t d ∧ free (cap l v t d)=d/2 ∧
      c*free (cap l v t d)<coherent 1 (cap l v t d) := by
  obtain ⟨l,hl,hx⟩ := weak_edge (by linarith only [hc] : 0<2-3*c/2)
  obtain ⟨v,hv,hy⟩ := strong_edge hl
  have ht : c<Ratio l v := by
    apply lt_of_lt_of_le _ (le_max_right _ _)
    rw [hy];linarith only [hx]
  exact ⟨l,v,sharp hl hv ht hw⟩

def ValidRatio (l v c : ℝ) :=
  ∀ P a b, Range P a b → inside l v P → worst P a b≤c*free (envelope P a b)

theorem smallest (hl : 1<l) (hv : l<v) :
    ValidRatio l v c ↔ Ratio l v≤c := by
  constructor
  · intro h
    apply le_of_not_gt
    intro hh
    obtain ⟨t,d,_,ht,_,he⟩ := sharp hl hv hh (by norm_num : (0:ℝ)<1)
    exact not_le.mpr he (h _ _ _ (family ht) (contained ht))
  intro h P a b hp he
  exact (precise hp he hl hv.le).trans (mul_le_mul_of_nonneg_right h (price_nonneg (profile hp)))

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.strong_edge
#print axioms Kasumi.PressureBox.weak_edge
#print axioms Kasumi.PressureBox.cannot_improve
#print axioms Kasumi.PressureBox.smallest
