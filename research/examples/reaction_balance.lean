import reaction_operator
import reaction_shock

/-! Work and heat at a nonlinear midpoint step. The signed velocity
pairing with the residual is kept separate from the physical channels.
For a compressive inlet the reversible term is the one from the
moving-front calculation. All inlet terms vanish on disconnection. -/
noncomputable section
namespace Kasumi.Reaction
open Finset

namespace Law

variable (l : Law)

/-- Pressure work received plus the change of internal energy flux. -/
def input (w : ℝ) :=
  l.load w * w + l.area * (max (l.wind-w) 0 * (1+push (l.wind-w))/2)

def reversible (w : ℝ) :=
  let r := max (l.wind-w) 0
  l.area * (mach r * (3 * mach r ^ 2 / (mach r ^ 2 + 2) - 1) / 2)

theorem inlet_trace (w b d : ℝ) (hp : 0 ≤ l.wind-w) :
    let a := upstream l.wind b d
    let z := downstream l.wind b d (l.wind-w) hp
    let D := l.wind - mach (l.wind-w)
    l.input w = l.area * ((FrontHeat.p pistonGas z - FrontHeat.p pistonGas a) * w +
      (FrontHeat.flux pistonGas normal D z - FrontHeat.flux pistonGas normal D a)) ∧
    l.reversible w = l.area * FrontHeat.rev pistonGas normal D a z ∧
    l.shock w = l.area * FrontHeat.shock pistonGas normal D a z := by
  dsimp only
  rw [pressure_jump,piston_internal,piston_rev,piston_heat]
  simp only [input,reversible,shock,load,max_eq_left hp,downstream]
  constructor
  · ring
  · exact ⟨trivial,trivial⟩

theorem inlet_split (w : ℝ) :
    l.input w = l.load w * w + l.reversible w + l.shock w := by
  rcases le_total 0 (l.wind-w) with hp|hn
  · have he := piston_power l.wind 0 0 hp
    rw [piston_rev] at he
    simp only [input,load,reversible,shock,max_eq_left hp]
    simp only [downstream] at he
    linear_combination -l.area * he
  · obtain ⟨h₁,h₂⟩ := closed hn
    have hm : mach 0 = 1 := by
      nlinarith only [mach_one (le_refl (0:ℝ)),mach_eq 0]
    simp [input,reversible,load,shock,max_eq_right hn,h₁,h₂,hm]
    norm_num

theorem reversible_nonneg (w : ℝ) : 0 ≤ l.reversible w := by
  let r := max (l.wind-w) 0
  have hm : 1 ≤ mach r := mach_one (le_max_right _ _)
  have hs : 1 ≤ 3 * mach r ^ 2 / (mach r ^ 2 + 2) := by
    rw [le_div_iff₀ (by positivity : 0 < mach r ^ 2 + 2)]
    nlinarith only [hm]
  exact mul_nonneg l.aperture (div_nonneg (mul_nonneg (zero_le_one.trans hm)
    (sub_nonneg.mpr hs)) (by norm_num))

end Law

namespace Grid
variable {I R : Type} [Fintype I] [Fintype R] (g : Grid I R)

def mechanics (x v : I → ℝ) :=
  (∑ i, g.mass i * (v i)^2/2) + ∑ j, (g.law j).energy (g.applyB x j)

def work (w : I → ℝ) := ∑ j, (g.law j).load (g.applyB w j) * g.applyB w j
def shockRate (w : I → ℝ) := ∑ j, (g.law j).shock (g.applyB w j)
def rate (k : Channel) (w : I → ℝ) :=
  ∑ j, if (g.law j).kind = k then (g.law j).visc (g.applyB w j) else 0

def heating (w : I → ℝ) :=
  g.shockRate w + g.rate .drag w + g.rate .fluid w + g.rate .solid w + g.rate .slip w

def reversibleRate (w : I → ℝ) := ∑ j, (g.law j).reversible (g.applyB w j)
def inputRate (w : I → ℝ) := ∑ j, (g.law j).input (g.applyB w j)

theorem shockRate_nonneg (w : I → ℝ) : 0 ≤ g.shockRate w :=
  sum_nonneg fun j _ => (g.law j).shock_nonneg _

theorem rate_nonneg (k : Channel) (w : I → ℝ) : 0 ≤ g.rate k w :=
  sum_nonneg fun j _ => ite_nonneg ((g.law j).visc_nonneg _) le_rfl

theorem heating_nonneg (w : I → ℝ) : 0 ≤ g.heating w :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (g.shockRate_nonneg w) (g.rate_nonneg _ w))
    (g.rate_nonneg _ w)) (g.rate_nonneg _ w)) (g.rate_nonneg _ w)

theorem heating_rows (w : I → ℝ) :
    g.heating w = g.shockRate w + ∑ j, (g.law j).visc (g.applyB w j) := by
  unfold heating rate
  simp only [add_assoc,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  cases (g.law j).kind <;> simp

theorem input_split (w : I → ℝ) :
    g.inputRate w = g.work w + g.reversibleRate w + g.shockRate w := by
  simp only [inputRate,Law.inlet_split,sum_add_distrib,work,reversibleRate,shockRate]

theorem impulse_work (h : ℝ) (x v w : I → ℝ) :
    (∑ i, g.residual h x v w i * w i) =
      (∑ i, g.mass i * ((reflect v w) i)^2/2) - (∑ i, g.mass i * (v i)^2/2) +
        h * ∑ j, g.stress h x w j * g.applyB w j := by
  rw [← transpose_work,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [residual,reflect,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem strain_work (h : ℝ) (x w : I → ℝ) :
    (∑ j, (g.law j).energy (g.applyB (shift h x w) j)) -
      (∑ j, (g.law j).energy (g.applyB x j)) + h * ∑ j, (g.law j).visc (g.applyB w j) =
      h * ((∑ j, g.stress h x w j * g.applyB w j) + g.work w) := by
  unfold work shift
  rw [← sum_sub_distrib,mul_sum,← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [shift_row]
  exact (g.law j).flux _ _ _

theorem balance (h : ℝ) (x v w : I → ℝ) :
    g.mechanics (shift h x w) (reflect v w) - g.mechanics x v + h*g.heating w =
      h*(g.work w + g.shockRate w) + ∑ i, g.residual h x v w i * w i := by
  rw [impulse_work,heating_rows]
  unfold mechanics
  linarith only [g.strain_work h x w]

theorem port_balance (h : ℝ) (x v w : I → ℝ) :
    g.mechanics (shift h x w) (reflect v w) - g.mechanics x v +
      h*(g.reversibleRate w + g.heating w) =
      h*g.inputRate w + ∑ i, g.residual h x v w i * w i := by
  rw [input_split]
  linarith only [g.balance h x v w]

theorem exact_balance {h : ℝ} {x v w : I → ℝ} (hw : g.residual h x v w = 0) :
    g.mechanics (shift h x w) (reflect v w) - g.mechanics x v +
      h*(g.reversibleRate w + g.heating w) = h*g.inputRate w := by
  simp [port_balance,hw]

end Grid
end Kasumi.Reaction
end
#print axioms Kasumi.Reaction.Law.inlet_trace
#print axioms Kasumi.Reaction.Law.inlet_split
#print axioms Kasumi.Reaction.Law.reversible_nonneg
#print axioms Kasumi.Reaction.Grid.shockRate_nonneg
#print axioms Kasumi.Reaction.Grid.rate_nonneg
#print axioms Kasumi.Reaction.Grid.heating_nonneg
#print axioms Kasumi.Reaction.Grid.heating_rows
#print axioms Kasumi.Reaction.Grid.input_split
#print axioms Kasumi.Reaction.Grid.impulse_work
#print axioms Kasumi.Reaction.Grid.strain_work
#print axioms Kasumi.Reaction.Grid.balance
#print axioms Kasumi.Reaction.Grid.port_balance
#print axioms Kasumi.Reaction.Grid.exact_balance
