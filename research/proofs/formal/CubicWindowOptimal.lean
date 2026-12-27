import CubicWindowExample
import CubicWindowTight

/-! All-width optimum and uniqueness for direct evaluation and arbitrary raw responses. The same real optimum lies in every open-left rational bracket. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {a b c h s t u w D E : ℝ}

variable {mode : Bool} {H : ℕ → ℝ} {δ : ℚ}

def unscale (mode : Bool) (A : ℝ) := if mode then A/2 else A

theorem span_unscale (mode : Bool) (A : ℝ) : spanBy mode (unscale mode A)=A := by
  cases mode <;> simp [unscale,spanBy]
  ring

theorem selected_mean (hc : CompleteAt (spanBy mode d) A p) (hd : 0<d) (hm : 0<m) :
    Solvable mode m d B ↔ unscale mode A≤B := by
  rw [signal_exact mode hm hd,Allows,←span_reflect mode,span_unscale]
  exact ⟨fun ha => hc.2.2.1.2 ha,fun he => ⟨_,hc.1,budget_up hc.2.1 he⟩⟩

theorem global_optimum (mode : Bool) (hd : 0<d) :
    ∃ A p, CompleteAt (spanBy mode d) A p ∧ ∀ m, 0<m →
      IsLeast {B : ℝ | Solvable mode m d B} (unscale mode A) := by
  obtain ⟨A,p,hc⟩ := all_widths (span_pos mode hd)
  exact ⟨A,p,hc,fun _ hm => ⟨(selected_mean hc hd hm).mpr le_rfl,
    fun _ h => (selected_mean hc hd hm).mp h⟩⟩

theorem optimal_shape (hc : CompleteAt (spanBy mode d) A p) (hd : 0<d) (hm : 0<m)
    (hq : Lobe.admissible 2 q) (he : ∀ i≤2, 0≤H i) :
    Fixed mode m d H q (m*unscale mode A+Lobe.surcharge 2 q H) ↔ ∃ c : ℝ, q=p+C c := by
  rw [fixed_box mode hq hm hd he,span_unscale]
  exact hc.2.2.2 _ hq

theorem bracket_contains (hd : 0<δ) (hc : CompleteAt (spanBy mode (δ:ℝ)) A p) (j : ℕ) :
    ((bracket mode δ j).1:ℝ)<unscale mode A ∧ unscale mode A≤((bracket mode δ j).2:ℝ) := by
  have ht := Rat.cast_pos (K:=ℝ) |>.mpr hd
  obtain ⟨hl,hu,_⟩ := bracket_exact mode (show 0<1 by decide) hd j
  rw [selected_mean hc ht (show 0<1 by decide)] at hl hu
  exact ⟨lt_of_not_ge hl,hu⟩

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.span_unscale
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.selected_mean
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.global_optimum
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.optimal_shape
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.bracket_contains
