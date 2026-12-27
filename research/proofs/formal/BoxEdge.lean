import BoxMarginal

/-! Two distinct states at the same upper total require opposite choices of shock versus work. A third, lower total makes the three component centers incompatible. -/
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

def fraction (l v : ℝ) := (slope v-slope l)/Speed l v
def imbalance (l v t : ℝ) := slope (v-t)-slope (l+t)

theorem tune (hl : 1<l) (hv : l<v) : 0<fraction l v ∧ fraction l v<1 ∧
    Speed l v*fraction l v=slope v-slope l := by
  have h₁ := strict_slope hl
  have h₂ := strict_slope (hl.trans hv)
  have hh := sub_pos.mpr (slope_mono hl hv)
  have hm : 0<Speed l v := lt_min h₂.1 (sub_pos.mpr h₁.2)
  rw [fraction]
  exact ⟨div_pos hh hm,(div_lt_one hm).mpr (lt_min
    (by linarith only [h₁.1]) (by linarith only [h₂.2])),mul_div_cancel₀ _ hm.ne'⟩

include A
theorem separation :
    imbalance l v t*t≤total heat [l,v]-total heat [l+t,v-t] := by
  have h₀ := (cold A).1
  have hl := A.positive
  have h₁ := A.split
  have hv : 1<v-t := by linarith only [hl,h₀,h₁]
  have hg := convex_heat.support _ hv v (by linarith only [hv,h₀])
  have hc := convex_heat.support (l+t) (by linarith only [hl,h₀]) l hl
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,imbalance]
  linarith only [hg,hc]

theorem penalty : d+imbalance l v t*t≤3*coherent 1 (cap l v t d) := by
  have h : Profile _ _ _ _ (cap l v t d) := profile (family A)
  have hh := (fit h.pos).mp (le_refl (coherent 1 (cap l v t d)))
  have hs := (h.heat.encloses _ (higher_ends A).1).2
  have hw := (h.work.encloses _ (higher_ends A).2).2
  have h₁ : (cap l v t d).load.lo=l+v-d := rfl
  have h₂ : ([l+t,v-t] : List ℝ).sum=l+v := by simp
  rw [h₂] at hw
  linarith only [hh.upper,hs,hw,h₁,separation A]

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.tune
#print axioms Kasumi.PressureBox.separation
#print axioms Kasumi.PressureBox.penalty
