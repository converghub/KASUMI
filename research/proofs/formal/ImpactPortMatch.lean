import ImpactPortLoss
import ImpactPortMidpoint
import ImpactError

/-! A reduced thermal comparison. Exact incoming and outgoing powers common to the continuum and the cell cancel. The resolved shear layers are sampled at their midpoints. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

open Coupled
def material (C ν k T : ℝ) := C*(ν-k*T/2)*T*7/3
def liquid (C ν T : ℝ) := C*ν*T/3

def Matched (d : Balance.Ledger) (u C ν k T : ℝ) :=
  Balance.Closed d ∧ d.last = d.first ∧ d.drag = release u T ∧
  d.fluid = liquid C ν T ∧ d.solid = material C ν k T

theorem cancellation (hm : 0 < m) (u C ν k t X : ℝ) :
    let outward := X + 2*(decay u 0 t)^2 + layers C ν k t
    X + cells m C ν k t - outward = -drain u (mesh m C) ν k t := by
  unfold drain
  dsimp only
  linarith only [spatial_gap hm C ν k t]

theorem layer_integral (C ν k T : ℝ) : (∫ t in (0:ℝ)..T, layers C ν k t) =
    liquid C ν T + material C ν k T := by
  have e : (∫ t in (0:ℝ)..T, layers C ν k t) =
      (liquid C ν T+material C ν k T)-(liquid C ν 0+material C ν k 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun t => liquid C ν t + material C ν k t) (fun t _ => ?_) ?_
    · have d := hasDerivAt_id' t
      convert ((d.const_mul (C*ν)).div_const 3).add
        (((((((d.const_mul k).div_const 2).const_sub ν).const_mul C).mul d).mul_const 7).div_const 3)
        using 1
      unfold layers
      ring
    apply Continuous.intervalIntegrable
    unfold layers
    fun_prop
  simpa [liquid,material] using e

theorem drag_integral (u T : ℝ) : (∫ t in (0:ℝ)..T, 2*(decay u 0 t)^2) = release u T := by
  rw [← show volume u 0 0 0 T - volume u 0 0 0 0 = release u T by
    rw [empty,volume,bias,release]; ring]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ?_) ?_
  · simpa only [drain,zero_mul,add_zero] using slope u 0 0 0 t
  apply Continuous.intervalIntegrable
  unfold Relax.decay
  fun_prop

theorem matched_exterior {d : Balance.Ledger} (hd : Matched d u x ν k T) :
    d.exterior-d.work-d.front-d.slip = ∫ t in (0:ℝ)..T, (2*(decay u 0 t)^2+layers x ν k t) := by
  rw [intervalIntegral.integral_add,drag_integral,layer_integral]
  · rcases hd with ⟨⟨he,_⟩,h₀,h₁,h₂,h₃⟩
    rw [h₀,h₁,h₂,h₃] at he
    linarith only [he]
  all_goals apply Continuous.intervalIntegrable
  · unfold Relax.decay
    fun_prop
  unfold layers
  fun_prop

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.cancellation
#print axioms Kasumi.Impact.Port.layer_integral
#print axioms Kasumi.Impact.Port.drag_integral
#print axioms Kasumi.Impact.Port.matched_exterior
