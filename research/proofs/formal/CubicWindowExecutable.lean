import CubicWindowMode

/-! The executable test is equivalent to feasibility in each estimator class. A passing rational budget also supplies the required scalar response in rational arithmetic. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {mode : Bool} {δ ε ξ : ℚ}

def accepts (mode : Bool) (δ ε : ℚ) :=
  decideFull (spanBy mode δ) (spanBy mode ε)

theorem cast_span (mode : Bool) (δ : ℚ) : ((spanBy mode δ:ℚ):ℝ)=spanBy mode (δ:ℝ) := by
  cases mode <;> simp [spanBy]

theorem cast_tune (mode : Bool) (δ ε : ℚ) :
    ((tune mode δ ε:ℚ):ℝ)=tune mode (δ:ℝ) (ε:ℝ) := by
  simp only [tune,cast_parameter,cast_span]

theorem accepts_exact (mode : Bool) (δ ε : ℚ) :
    accepts mode δ ε=true ↔ 0<(δ:ℝ) ∧ Allows mode (δ:ℝ) (ε:ℝ) := by
  rw [accepts,decide_exact,cast_span,cast_span,Allows]
  have he : 0<spanBy mode (δ:ℝ) ↔ 0<(δ:ℝ) := by cases mode <;> simp [spanBy]
  rw [he]

theorem exact_solver (hm : 0<m) (hd : 0<δ) :
    accepts mode δ ε=true ↔ Solvable mode m (δ:ℝ) (ε:ℝ) := by
  have hh := Rat.cast_pos (K:=ℝ) |>.mpr hd
  rw [accepts_exact,and_iff_right hh,signal_exact mode hm hh]

theorem cast_side (D A a b : ℚ) :
    ((oneSide D A a b:ℚ):ℝ)=oneSide (D:ℝ) (A:ℝ) (a:ℝ) (b:ℝ) := by
  have he : a+b≤1 ↔ (a:ℝ)+b≤1 := by exact_mod_cast Iff.rfl
  simp only [oneSide,←he]
  split <;> simp [cast_curve]

theorem cast_answer (d A v : ℚ) :
    ((answer d A v:ℚ):ℝ)=answer (d:ℝ) (A:ℝ) (v:ℝ) := by
  have he : 2*d≤1/2 ↔ 2*(d:ℝ)≤1/2 := by simpa using cast_half (2*d)
  simp only [answer,←he]
  split <;> simp [cast_side,cast_choice,leftEnd,rightEnd]

theorem cast_raw (mode : Bool) (δ ε v : ℚ) :
    ((raw mode δ ε v:ℚ):ℝ)=raw mode (δ:ℝ) (ε:ℝ) (v:ℝ) := by
  cases mode <;> simp [raw,cast_curve,cast_tune,cast_answer]

theorem single_exact (ht : accepts mode δ ε=true) (v : ℚ)
    (hx : x∈Icc (0:ℝ) 1) (hv : (v:ℝ)∈Icc (0:ℝ) 1) (he : |x-v|≤(δ:ℝ)) :
    |curve (tune mode (δ:ℝ) (ε:ℝ)) x-((raw mode δ ε v:ℚ):ℝ)|≤(ε:ℝ) := by
  obtain ⟨hd,ha⟩ := (accepts_exact ..).mp ht
  rw [←eval_curve,cast_raw]
  exact signal_bound hd ha _ hx _ hv he

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.cast_span
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.cast_tune
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.accepts_exact
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.exact_solver
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.cast_side
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.cast_answer
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.cast_raw
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.single_exact
