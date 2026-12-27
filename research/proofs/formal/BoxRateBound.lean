import BoxSharp

/-! A quantitative finite-width witness. The additive deficit from the sharp ratio times the independent radius is at most one third of the squared interval width. -/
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

theorem slope_limit (hx : 1<x) (hy : 1<y) :
    16/((x+3)^2*(y+3))<1/4 := by
  have h₁ : 4<x+3 := by linarith only [hx]
  have h₂ : 4<y+3 := by linarith only [hy]
  have h₃ : 16<(x+3)^2 := by nlinarith only [h₁]
  have h₄ := mul_lt_mul_of_pos_right h₃ (by linarith only [h₂] : 0<y+3)
  rw [div_lt_iff₀ (by linarith only [h₂,h₄] : 0<(x+3)^2*(y+3))]
  linarith only [h₂,h₄]

theorem slope_speed (hx : 1<x) (h : x≤y) : slope y-slope x≤(y-x)/2 := by
  have hy := hx.trans_le h
  have h₁ : 0<x+3 := by linarith
  have h₂ : 0<y+3 := by linarith
  have h₃ := add_lt_add (slope_limit hx hy) (slope_limit hy hx)
  have hh : slope y-slope x=(16/((x+3)^2*(y+3))+16/((y+3)^2*(x+3)))*(y-x) := by
    unfold slope;field_simp;ring
  rw [hh]
  exact (mul_le_mul_of_nonneg_right h₃.le (sub_nonneg.mpr h)).trans_eq (by ring)

include A
theorem near_ends : slope v-slope l-t≤ imbalance l v t := by
  have hl := A.positive
  have hv := A.split
  have ht := (cold A).1
  have h₁ := slope_speed hl (by linarith only [ht] : l≤l+t)
  have h₂ := slope_speed (by linarith only [hl,hv,ht] : 1<v-t) (sub_le_self v ht.le)
  unfold imbalance;linarith only [h₁,h₂]

theorem loss (he : d=fraction l v*t) (hm : 1<Ratio l v) :
    Ratio l v*free (cap l v t d)-t^2/3≤coherent 1 (cap l v t d) := by
  have h : (slope v-slope l)*t=Speed l v*d := by
    rw [←(tune A.positive (cold A).2).2.2,mul_assoc,←he]
  have hv : 1<2*(1+Speed l v)/3 :=
    (lt_max_iff.mp hm).resolve_left (lt_irrefl _)
  rw [marginal A h,Ratio,max_eq_right hv.le]
  have hp := mul_le_mul_of_nonneg_right (near_ends A) (cold A).1.le
  linarith only [penalty A,h,hp]

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.slope_limit
#print axioms Kasumi.PressureBox.slope_speed
#print axioms Kasumi.PressureBox.near_ends
#print axioms Kasumi.PressureBox.loss
