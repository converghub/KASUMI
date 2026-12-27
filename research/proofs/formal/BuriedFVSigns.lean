import BuriedFVBias

/-! Each nonzero schedule has iteration error greater than twice the magnitude of the time error. The signs and a computable two-sided bound hold along whole histories rather than just a single step. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

def available (a : Range) := 4*density a*seed a^2
def timeError (a : Range) (H : List ℝ) := changeU a implicitStep H-changeExact a H.sum
def iterError (a : Range) (H : List ℝ) := changeU a predictor H-changeU a implicitStep H

theorem available_pos (a : Range) : 0 < available a :=
  mul_pos (mul_pos (by norm_num) (density_pos a)) (sq_pos_of_pos (seed_bounds a).1)

theorem heat_scale (a : Range) (m : Method) (H : List ℝ) :
    changeU a m H = available a*(1-gain a m H^2) := by
  unfold changeU available heat
  ring

theorem exact_scale (a : Range) (t : ℝ) :
    changeExact a t = available a*(1-decay (scale a t)) := by
  rw [changeExact,heat,continuousZ,mul_pow,sq (exp _),←exp_add,
    show -scale a t + -scale a t = -(2*scale a t) by ring,available,decay]
  ring

theorem iteration_scale (a : Range) (H : List ℝ) :
    iterError a H = available a*separation a H := by
  rw [iterError,heat_scale,heat_scale,separation]
  ring

theorem bias_scale (a : Range) (H : List ℝ) :
    iterError a H+2*timeError a H = available a*bias a H := by
  rw [iterError,timeError,heat_scale,heat_scale,exact_scale,bias,increment_sum]
  ring

variable (w : Schedule a H)
include w
theorem bias_rate :
    15/14*P (increments a H) 3 ≤ bias a H ∧
    bias a H ≤ (increments a H).sum*separation a H := by
  have hs := small_increments w
  refine ⟨?_,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hs.upper] :
      15/14 ≤ 4/3-11/3*(increments a H).sum) (Pnonneg hs 3)) (bias_lower w)
  apply (bias_upper w).trans
  have ht := List.sum_nonneg hs.nonneg
  have hv : 4/3+(increments a H).sum^2 ≤ 3/2 := by
    linarith only [pow_le_pow_left₀ ht hs.upper 2]
  linarith only [mul_le_mul_of_nonneg_right hv (Pnonneg hs 3),Pnext hs 2,
    mul_le_mul_of_nonneg_left (separation_bounds w).1 ht]

theorem signs (ht : 0 < H.sum) :
    timeError a H < 0 ∧ 2*|timeError a H| < iterError a H ∧
      (1-scale a H.sum)*iterError a H ≤ 2*|timeError a H| := by
  have hs := small_increments w
  have hu : timeError a H < 0 := sub_neg.mpr (strict_heat w ht).time
  have hn := Ppos hs 3 (by rw [increment_sum]; exact scale_pos a ht)
  have hv : 0 < bias a H := lt_of_lt_of_le (by positivity) (bias_rate w).1
  have hρ := available_pos a
  have hh := mul_le_mul_of_nonneg_left (bias_rate w).2 hρ.le
  rw [increment_sum] at hh
  rw [abs_of_neg hu]
  refine ⟨hu,?_,?_⟩
  · linarith only [bias_scale a H,mul_pos hρ hv]
  rw [iteration_scale]
  linarith only [hh,show available a*separation a H+2*timeError a H =
    available a*bias a H by rw [←iteration_scale,bias_scale]]

theorem iter_interval :
    3/2*available a*P (increments a H) 2 ≤ iterError a H ∧
    iterError a H ≤ 2*available a*P (increments a H) 2 := by
  have hv := (available_pos a).le
  rw [iteration_scale]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left (separation_bounds w).1 hv],
    by linarith only [mul_le_mul_of_nonneg_left (separation_bounds w).2 hv]⟩

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.available_pos
#print axioms Kasumi.BuriedFV.heat_scale
#print axioms Kasumi.BuriedFV.exact_scale
#print axioms Kasumi.BuriedFV.iteration_scale
#print axioms Kasumi.BuriedFV.bias_scale
#print axioms Kasumi.BuriedFV.bias_rate
#print axioms Kasumi.BuriedFV.signs
#print axioms Kasumi.BuriedFV.iter_interval
