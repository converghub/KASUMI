import BoxPair

/-! At a specific sum-uncertainty width neither individual heat nor work is harder to locate than total pressure. A joint constraint can still be active. -/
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

def cap (l v t d : ℝ) := envelope (duo l v t) (l+v-d) (l+v)
def offset (l v t : ℝ) := total heat (startFor l v t)

theorem width_from (h : Exact D u e) (hh : ∀ p∈D, u p∈Icc x y) :
    e.hi-e.lo≤y-x := by
  obtain ⟨p,hp,ep⟩ := h.low
  obtain ⟨v,hv,ev⟩ := h.high
  rw [←ep,←ev]
  exact sub_le_sub (hh _ hv).2 (hh _ hp).1

include A
theorem individual (h : X∈Domain (duo l v t) (l+v-d) (l+v)) :
    total heat X∈Icc (offset l v t+slope l*(t-d)) (offset l v t+slope v*t) ∧
    (1*X.sum-total heat X)∈Icc
      (l+v-t-offset l v t+(1-slope v)*(t-d))
      (l+v-t-offset l v t+(1-slope l)*t) := by
  have hh : (startFor l v t).sum=l+v-t := by simp [startFor];ring
  obtain ⟨hs,ht⟩ := initial_for h.1
  have hv := gradient A.positive (occupy (contained A) hs) (occupy (contained A) h.1) ht
  rw [hh] at hv
  have hx : X.sum∈Icc (l+v-d) (l+v) := h.2
  have hi := strict_slope A.positive
  have hj := strict_slope (A.positive.trans (cold A).2)
  have h₁ := mul_le_mul_of_nonneg_left hx.1 hi.1.le
  have h₂ := mul_le_mul_of_nonneg_left hx.2 hj.1.le
  have h₃ := mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr hj.2.le)
  have h₄ := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr hi.2.le)
  unfold offset
  exact ⟨⟨by linarith only [hv.1,h₁],by linarith only [hv.2,h₂]⟩,
    by linarith only [hv.2,h₃],by linarith only [hv.1,h₄]⟩

theorem marginal (hs : (slope v-slope l)*t=Speed l v*d) : free (cap l v t d)=d/2 := by
  have hp : Profile _ _ _ _ (cap l v t d) := profile (family A)
  have hf := width_from hp.heat (fun X hx => (individual A hx).1)
  have hw := width_from hp.work (fun X hx => (individual A hx).2)
  have hl : (cap l v t d).load.radius=d/2 := by
    change (l+v-(l+v-d))/2=_;ring
  have h₁ := mul_le_mul_of_nonneg_right (min_le_right (slope v) (1-slope l)) A.width.le
  have h₂ := mul_le_mul_of_nonneg_right (min_le_left (slope v) (1-slope l)) A.width.le
  rw [←show min (slope v) (1-slope l)=Speed l v from rfl] at hs
  rw [free,hl]
  apply max_eq_left
  rw [max_le_iff,Span.radius,Span.radius]
  exact ⟨by linarith only [hf,h₁,hs],by linarith only [hw,h₂,hs]⟩

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.width_from
#print axioms Kasumi.PressureBox.individual
#print axioms Kasumi.PressureBox.marginal
