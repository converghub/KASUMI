import CubicWindowTransition
import CubicWindowContact

/-! Continuity and opposite signs at the clipped endpoints determine the balancing cubic root throughout the intermediate interval. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {a b c h s t u w D E : ℝ}

theorem start_zero : excess transition transition=0 := by
  unfold excess crest descent shoulder
  linarith only [congrArg (fun x : ℝ => transition*x) transition_eq]

theorem to_left (hl : transition≤h) (hh : h≤1/2) : excess h transition≤0 := by
  have hd : 3/16≤shoulder transition := by
    unfold shoulder
    nlinarith only [transition_bounds.2]
  have hu := descent_increasing hd (by linarith only [transition_bounds.1]) hl hh
  exact (sub_le_sub_left hu (crest transition)).trans_eq start_zero

theorem to_right (hl : transition≤h) : 0≤excess h (min h (1/4)) := by
  have hp : 0<h := by linarith only [transition_bounds.1,hl]
  rcases le_total h (1/4) with he|he
  · rw [min_eq_left he]
    have hv : 0≤18-19*(h+transition) := by linarith only [he,transition_bounds.2]
    have hu := mul_nonneg (sub_nonneg.mpr hl) hv
    have hs : 0≤18*h-19*h^2-3 := by linarith only [hu,transition_eq]
    unfold excess crest descent shoulder
    linarith only [mul_nonneg hp.le hs]
  rw [min_eq_right he,excess,show shoulder (1/4)=3/16 by norm_num [shoulder],
    show crest (1/4)=1/16 by norm_num [crest]]
  exact sub_nonneg.mpr (broad_drop hp.le)

theorem balanced (hl : transition≤h) (hh : h≤1/2) : ∃! u, Contact h u := by
  have hv := le_min hl transition_bounds.2.le
  have hc : Continuous (excess h) := by unfold excess crest descent shoulder;fun_prop
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hv hc.continuousOn
    (show (0:ℝ)∈Icc (excess h transition) (excess h (min h (1/4))) from
      ⟨to_left hl hh,to_right hl⟩)
  obtain ⟨hw,hv⟩ := le_min_iff.mp hu.2
  have ht : Contact h u := ⟨by linarith only [transition_bounds.1,hu.1],hw,hv,he⟩
  exact ⟨u,ht,fun _ he => unique_contact (ht.1.trans_le hw) he ht⟩

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.start_zero
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.to_left
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.to_right
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.balanced
