import CubicWindowSquare

/-! The rational decision procedure covers every positive width and returns a rational shape for each attainable rational budget. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {a b c h s t u w D E : ℝ}

def parameter {K : Type} [_root_.Field K] [LinearOrder K] (h A : K) :=
  if h≤1/2 then choiceD h A else 3/16

def localTest (D h A : ℚ) :=
  if 3/4≤D then decide (0≤A)
  else if D≤3*(1/2-h)^2 then decide (curve D h≤A)
  else decide (0≤shift D A ∧ radicand D≤(shift D A)^2)

def decideFull (h A : ℚ) :=
  if h≤0 then false
  else if h≤1/2 then localTest (choiceD h A) h A
  else decide (1/16≤A)

theorem prescribed (hh : 0<h) (ha : Offered 2 h A) :
    Budget (cubicCurve (parameter h A)) 1 h A := by
  rw [parameter]
  split
  · rename_i he
    exact build_short hh he ((short_iff hh he).mp ha)
  rename_i he
  exact budget_up (broad_budget _) ((long_iff (le_of_not_ge he)).mp ha)


theorem cast_curve (D t : ℚ) : ((curve D t:ℚ):ℝ)=curve (D:ℝ) (t:ℝ) := by simp [curve]

theorem cast_choice (h A : ℚ) : ((choiceD h A:ℚ):ℝ)=choiceD (h:ℝ) (A:ℝ) := by simp [choiceD]

theorem cast_half (h : ℚ) : h≤1/2 ↔ (h:ℝ)≤1/2 := by
  rw [←Rat.cast_le (K:=ℝ)]
  push_cast
  rfl

theorem cast_parameter (h A : ℚ) : ((parameter h A:ℚ):ℝ)=parameter (h:ℝ) (A:ℝ) := by
  simp only [parameter,←cast_half]
  split <;> simp [cast_choice]

theorem cast_test (D h A : ℚ) : localTest D h A=true ↔ Fits (D:ℝ) (h:ℝ) (A:ℝ) := by
  have he : 3/4≤D ↔ 3/4≤(D:ℝ) := by
    rw [←Rat.cast_le (K:=ℝ)]
    push_cast
    rfl
  have hs : D≤3*(1/2-h)^2 ↔ (D:ℝ)≤3*(1/2-(h:ℝ))^2 := by
    rw [←Rat.cast_le (K:=ℝ)]
    push_cast
    rfl
  simp only [localTest,Fits,←he,←hs]
  split
  · simp
  split <;> rw [decide_eq_true_eq]
  · rw [←cast_curve,Rat.cast_le]
  rw [←Rat.cast_nonneg (K:=ℝ),←Rat.cast_le (K:=ℝ)]
  simp [shift,radicand]

theorem decide_exact (h A : ℚ) :
    decideFull h A=true ↔ 0<(h:ℝ) ∧ Offered 2 (h:ℝ) (A:ℝ) := by
  rw [decideFull]
  split
  · rename_i he
    have ht := not_lt_of_ge (Rat.cast_nonpos (K:=ℝ) |>.mpr he)
    simp [ht]
  rename_i he
  have hh := Rat.cast_pos (K:=ℝ) |>.mpr (lt_of_not_ge he)
  rw [and_iff_right hh,←passes_iff hh]
  simp only [Passes,←cast_half]
  split
  · rw [cast_test,cast_choice]
  rw [decide_eq_true_eq,←Rat.cast_le (K:=ℝ)]
  push_cast
  rfl

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.prescribed
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.cast_curve
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.cast_choice
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.cast_half
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.cast_parameter
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.cast_test
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.decide_exact
