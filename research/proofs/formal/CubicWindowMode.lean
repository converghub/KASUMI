import CubicWindowReport

/-! Unified direct and report modes. The flexible response mode allows any function of the full raw vector. Both classes fix the linear lower-sum correction before measurement. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {a b c h s t u w D E : ℝ}

def spanBy {K : Type} [_root_.Field K] (mode : Bool) (x : K) := if mode then 2*x else x

def tune {K : Type} [_root_.Field K] [LinearOrder K] (mode : Bool) (d B : K) :=
  parameter (spanBy mode d) (spanBy mode B)

def raw {K : Type} [_root_.Field K] [LinearOrder K] (mode : Bool) (d B v : K) :=
  if mode then answer d (2*B) v else curve (tune mode d B) v

def Allows (mode : Bool) (d B : ℝ) := Offered 2 (spanBy mode d) (spanBy mode B)

def Solvable (mode : Bool) (m : ℕ) (d B : ℝ) :=
  if mode then ∃ p R, Lobe.admissible 2 p ∧ Responds 2 m d (fun _ => 0) p R (m*B)
  else ∃ p, Lobe.admissible 2 p ∧ Noisy 2 m d (fun _ => 0) p (m*B)

theorem span_pos (mode : Bool) (hd : 0<d) : 0<spanBy mode d := by
  cases mode <;> simp [spanBy,hd]

theorem span_mono (mode : Bool) (h : x≤y) : spanBy mode x≤spanBy mode y := by
  cases mode <;> simp [spanBy,h]

theorem signal_exact (mode : Bool) (hm : 0<m) (hd : 0<d) :
    Solvable mode m d B ↔ Allows mode d B := by
  cases mode
  · exact ⟨by rintro ⟨p,hp,hb⟩;exact ⟨p,hp,(cost_iff hp hm).mp hb⟩,
      by rintro ⟨p,hp,hb⟩;exact ⟨p,hp,(cost_iff hp hm).mpr hb⟩⟩
  have hf : ∀ p, Lobe.admissible 2 p →
      ((∃ R, Responds 2 m d (fun _ => 0) p R (m*B)) ↔ Budget p 1 (2*d) (2*B)) := by
    intro p hp
    simpa [Lobe.surcharge] using equivalent_box (B:=B)
      hp hm hd.le (E:=fun _ => 0) (fun _ _ => le_rfl)
  constructor
  · rintro ⟨p,R,hp,hb⟩
    exact ⟨_,hp,(hf p hp).mp ⟨R,hb⟩⟩
  rintro ⟨p,hp,hb⟩
  obtain ⟨R,hR⟩ := (hf p hp).mpr hb
  exact ⟨p,R,hp,hR⟩

theorem signal_bound {mode : Bool} (hd : 0<d) (ha : Allows mode d B) :
    Responsive d (cubicCurve (tune mode d B)) (raw mode d B) B := by
  cases mode
  · intro x hx v hv he
    simp only [raw,Bool.false_eq_true,if_false,←eval_curve]
    exact both_orders (prescribed hd ha) hx hv he
  have hu := report_scalar (A:=2*B) hd ha
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] at hu
  exact hu

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.span_pos
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.span_mono
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.signal_exact
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.signal_bound
