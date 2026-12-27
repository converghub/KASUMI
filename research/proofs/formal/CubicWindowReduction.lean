import CubicWindowRequired
import CubicWindowArcs

/-! Exact real feasibility reduces to one cubic envelope on short windows. At and above half the unit length, the minimum is constant. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {a b c h s t u w D E : ℝ}

theorem build_short (hh : 0<h) (hh' : h≤1/2) (he : Envelope (choiceD h A) h A) :
    Budget (cubicCurve (choiceD h A)) 1 h A := by
  intro x y hx hxy hy hw
  have hs := sub_nonneg.mpr hxy
  rw [eval_curve,eval_curve,abs_le]
  refine ⟨?_,(upper_arc _ hx hxy hy).trans (he _ ⟨hs,hw⟩)⟩
  refine le_trans (neg_le_neg ?_) (lower_arc _ hxy)
  exact (descent_increasing (envelope_floor hh he) hs hw hh').trans_eq (descent_choice hh A)

theorem short_iff (hh : 0<h) (hh' : h≤1/2) :
    Offered 2 h A ↔ Envelope (choiceD h A) h A :=
  ⟨fun ha => envelope_forced ha hh (by linarith only [hh']),
    fun he => ⟨_,cubic_monic _,build_short hh hh' he⟩⟩

theorem broad_budget (h : ℝ) : Budget (cubicCurve (3/16)) 1 h (1/16) := by
  intro x y hx hxy hy _
  rw [eval_curve,eval_curve,abs_le]
  refine ⟨?_,(upper_arc _ hx hxy hy).trans (broad_top (by linarith only [hx,hy]))⟩
  exact (neg_le_neg (broad_drop (sub_nonneg.mpr hxy))).trans (lower_arc _ hxy)

theorem long_iff (hh : 1/2≤h) : Offered 2 h A ↔ 1/16≤A := by
  constructor
  · rintro ⟨_,hp,hb⟩
    have hu := hard_floor ⟨_,hp,budget_down hb hh⟩ (by norm_num) (by norm_num)
    linarith only [hu]
  exact fun ha => ⟨_,cubic_monic _,budget_up (broad_budget _) ha⟩

theorem broad_minimal (hh : 1/2≤h) :
    IsLeast {A : ℝ | Offered 2 h A} (1/16) :=
  ⟨(long_iff hh).mpr le_rfl,fun _ h => (long_iff hh).mp h⟩

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.build_short
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.short_iff
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.broad_budget
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.long_iff
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.broad_minimal
