import BoxAttainment

/-! Here the shock response comes from the physical pressure ratio. The heat and reversible compression functions partition each pressure increment. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

def heat (x : K) := (x-1)^2/(x+3)
def slope (x : ℝ) := 1-16/(x+3)^2
def loadUnit (x : ℝ) := x-1

theorem continuous_heat : ContinuousOn (heat : ℝ → ℝ) (Ioi 1) := by
  exact (continuousOn_id.sub continuousOn_const |>.pow 2).div
    (continuousOn_id.add continuousOn_const) fun x h => by
      change 1<x at h
      change x+3≠0
      linarith only [h]

theorem difference (hx : 1<x) (hy : 1<y) :
    heat y-heat x=(1-16/((x+3)*(y+3)))*(y-x) := by
  have h₁ : 0<x+3 := by linarith
  have h₂ : 0<y+3 := by linarith
  unfold heat
  field_simp
  ring

theorem support (hx : 1<x) (hy : 1<y) :
    heat y-heat x-slope x*(y-x)=16*(y-x)^2/((x+3)^2*(y+3)) := by
  have h₁ : 0<x+3 := by linarith
  have h₂ : 0<y+3 := by linarith
  rw [difference hx hy,slope]
  field_simp
  ring

theorem convex_heat : ConvexResponse heat slope := by
  constructor
  · intro x hx y hy
    have h₁ : 0<x+3 := by linarith
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ h₁.le (add_le_add_right hy _) _)) _
  intro x hx y hy
  have h₁ : 0<x+3 := by linarith
  have h₂ : 0<y+3 := by linarith
  rw [←sub_nonneg,support hx hy]
  positivity

theorem gentle_heat : Gentle heat := by
  intro x hx y hy
  have h₁ : 4<x+3 := by linarith
  have h₂ : 4<y+3 := by linarith
  have h₃ : 16<(x+3)*(y+3) := by nlinarith only [h₁,h₂]
  have h₄ : 0<(x+3)*(y+3) := by linarith
  have h₅ := (div_lt_one h₄).mpr h₃
  have h₆ := div_pos (by norm_num : (0:ℝ)<16) h₄
  rw [←sub_nonneg,difference hx (hx.trans_le hy)]
  exact ⟨mul_nonneg (sub_nonneg.mpr h₅.le) (sub_nonneg.mpr hy),
    mul_le_of_le_one_left (sub_nonneg.mpr hy) (sub_le_self _ h₆.le)⟩

def envelope (P : List (Span K)) (a b : K) := balanced P a b heat
def worst (P : List (Span K)) (a b : K) := coherent 1 (envelope P a b)
def chooseLoad (P : List (Span K)) (a b : K) := centerX 1 (envelope P a b)
def chooseHeat (P : List (Span K)) (a b : K) := representative 1 (envelope P a b) heat P

theorem profile (H : Range P a b) :
    Profile (Domain P a b) List.sum (total heat) 1 (envelope P a b) :=
  region H convex_heat continuous_heat gentle_heat

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.continuous_heat
#print axioms Kasumi.PressureBox.difference
#print axioms Kasumi.PressureBox.support
#print axioms Kasumi.PressureBox.convex_heat
#print axioms Kasumi.PressureBox.gentle_heat
#print axioms Kasumi.PressureBox.profile
