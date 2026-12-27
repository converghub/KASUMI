import CubicWindowDecision
import CubicWindowAll
import CubicWindowRule

/-! A direct formula attains the least error among arbitrary scalar responses at every positive sensor tolerance. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {a b c h s t u w D E : ℝ}

def answer {K : Type} [_root_.Field K] [LinearOrder K] (d A v : K) :=
  if 2*d≤1/2 then oneSide (choiceD (2*d) A) A (leftEnd d v) (rightEnd d v)
  else 1/32

theorem report_scalar (hd : 0<d) (ha : Offered 2 (2*d) A) :
    Responsive d (cubicCurve (parameter (2*d) A)) (answer d A) (A/2) := by
  have hh := mul_pos two_pos hd
  intro x hx v _ he
  rw [answer,parameter,eval_curve]
  by_cases h₀ : 2*d≤1/2
  · rw [if_pos h₀,if_pos h₀]
    have hw := (short_iff hh h₀).mp ha
    have ht := clipped hx he
    exact one_side_error (envelope_floor hh hw) (le_max_left _ _) ht.1 ht.2 (min_le_left _ _)
      (clip_width _ _) h₀ (build_short hh h₀ hw)
  rw [if_neg h₀,if_neg h₀]
  have hu := (long_iff (le_of_not_ge h₀)).mp ha
  rw [abs_le]
  constructor <;> linarith only [hu,(broad_curve hx).1,(broad_curve hx).2]

theorem scalar_realizable (hd : 0<d) :
    (∃ p F, Lobe.admissible 2 p ∧ Responsive d p F (A/2)) ↔ Offered 2 (2*d) A := by
  constructor
  · rintro ⟨p,F,hp,hf⟩
    have hh := halves hf
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at hh
    exact ⟨p,hp,hh⟩
  exact fun ha => ⟨_,_,cubic_monic _,report_scalar hd ha⟩

theorem optimal_report (hd : 0<d) (hc : CompleteAt (2*d) A p) :
    Responsive d (cubicCurve (parameter (2*d) A)) (answer d A) (A/2) ∧
    IsLeast {B : ℝ | ∃ p F, Lobe.admissible 2 p ∧ Responsive d p F B} (A/2) := by
  have hf := report_scalar hd hc.2.2.1.1
  refine ⟨hf,⟨_,_,cubic_monic _,hf⟩,?_⟩
  rintro B ⟨q,F,hq,hu⟩
  exact (div_le_iff₀' (by norm_num : (0:ℝ)<2)).mpr
    (hc.2.2.1.2 ⟨q,hq,halves hu⟩)

theorem all_reports (hd : 0<d) :
    ∃ A, Responsive d (cubicCurve (parameter (2*d) A)) (answer d A) (A/2) ∧
      IsLeast {B : ℝ | ∃ p F, Lobe.admissible 2 p ∧ Responsive d p F B} (A/2) := by
  obtain ⟨A,p,h⟩ := all_widths (mul_pos two_pos hd)
  exact ⟨A,optimal_report hd h⟩

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.report_scalar
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.scalar_realizable
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.optimal_report
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.all_reports
