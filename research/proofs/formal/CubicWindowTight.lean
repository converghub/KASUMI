import CubicWindowSensor
import CubicWindowBracket

/-! A passing non-saturated design spends exactly the requested budget on its central step. The same fixed-coefficient statement includes arbitrary independent lower-sum errors. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {a b c h s t u w D E : ℝ}

variable {mode : Bool} {H : ℕ → ℝ}

def Fixed (mode : Bool) (m : ℕ) (d : ℝ) (H : ℕ → ℝ) (p : ℝ[X]) (A : ℝ) :=
  if mode then ∃ R, Responds 2 m d H p R A else Noisy 2 m d H p A

theorem shape_curve (D : ℝ) : shape (cubicCurve D)=D := by
  norm_num [shape,cubicCurve,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X]
  ring

theorem fixed_box (mode : Bool) (hp : Lobe.admissible 2 p) (hm : 0<m) (hd : 0<d)
    (he : ∀ i≤2, 0≤H i) :
    Fixed mode m d H p (m*B+Lobe.surcharge 2 p H) ↔
    Budget p 1 (spanBy mode d) (spanBy mode B) := by
  cases mode
  · exact exact_box hp hm he
  exact equivalent_box hp hm hd.le he

theorem span_reflect (mode : Bool) : spanBy mode x≤spanBy mode y ↔ x≤y := by
  cases mode <;> simp [spanBy]

theorem short_tight (ha : Allows mode d B) (hd : 0<d) (hs : spanBy mode d≤1/2) :
    Budget (cubicCurve (tune mode d B)) 1 (spanBy mode d) (spanBy mode A) ↔ B≤A := by
  constructor
  · intro hb
    have hu := center_forced (cubic_monic _) hb (span_pos mode hd).le (by linarith only [hs])
    rw [shape_curve,tune,parameter,if_pos hs,descent_choice (span_pos mode hd),span_reflect] at hu
    exact hu
  exact fun he => budget_up (prescribed (span_pos mode hd) ha) (span_mono mode he)

theorem long_tight (hs : 1/2<spanBy mode d) (B : ℝ) :
    Budget (cubicCurve (tune mode d B)) 1 (spanBy mode d) (spanBy mode A) ↔
    (broadB mode:ℝ)≤A := by
  rw [tune,parameter,if_neg (not_le_of_gt hs),←span_reflect mode,broad_span]
  exact ⟨fun hb => (long_iff hs.le).mp ⟨_,cubic_monic _,hb⟩,
    fun he => budget_up (broad_budget _) he⟩

theorem fixed_exact (ha : Allows mode d B) (hm : 0<m) (hd : 0<d)
    (he : ∀ i≤2, 0≤H i) :
    let q := cubicCurve (tune mode d B)
    Fixed mode m d H q (m*A+Lobe.surcharge 2 q H) ↔
      (if spanBy mode d≤1/2 then B else (broadB mode:ℝ))≤A := by
  dsimp only
  rw [fixed_box mode (cubic_monic _) hm hd he]
  split
  · exact short_tight ha hd (by assumption)
  rename_i h
  exact long_tight (lt_of_not_ge h) B

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.shape_curve
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.fixed_box
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.span_reflect
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.short_tight
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.long_tight
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.fixed_exact
