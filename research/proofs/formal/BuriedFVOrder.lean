import BuriedFVEnvelope

/-! Strict ordering for any nonzero elapsed time. Even the larger of the two discrete heat increments is below 64/833 of the true drag alone. -/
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

def cap (a : Range) (t : ℝ) := 8*kappa*t*seed a^2

theorem scaled_cap (a : Range) (t : ℝ) :
    cap a t=4*density a*seed a^2*(2*scale a t) := by
  unfold cap
  linear_combination -8*seed a^2*paid a t

theorem predictor_cap (w : Schedule a H) (ht : 0 < H.sum) :
    changeU a predictor H < cap a H.sum := by
  have hv := envelope w
  have he := scale_pos a ht
  have hm : (1-scale a H.sum)^2 ≤ (gain a predictor H)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (safe (allowed_time w)).limited) hv.linear 2
  have hh : 1-(gain a predictor H)^2 < 2*scale a H.sum := by
    linarith only [hm,sq_pos_of_pos he]
  rw [changeU,heat,scaled_cap,mul_pow]
  have hρ := density_pos a
  have hz := (seed_bounds a).1
  linarith only [mul_lt_mul_of_pos_left hh
    (show 0 < 4*density a*seed a^2 by positivity)]

theorem cap_projection (ht : t ∈ Icc 0 (window a)) (hp : 0 < t) :
    cap a t < (64/119)*changeProjected a t := by
  have hs := mul_lt_mul_of_pos_left (seed_bounds a).2 (seed_bounds a).1
  rw [cap,kappa,shadow_gain ht]
  linarith only [mul_lt_mul_of_pos_left hs hp]

theorem projection_drag (ht : t ∈ Icc 0 (window a)) (hp : 0 < t) :
    changeProjected a t < (1/7)*(16*t) := by
  rw [shadow_gain ht]
  linarith only [mul_lt_mul_of_pos_left (seed_bounds a).2 hp]

structure HeatOrder (a : Range) (H : List ℝ) : Prop where
  positive : 0 < changeU a implicitStep H
  time : changeU a implicitStep H < changeExact a H.sum
  iteration : changeExact a H.sum < changeU a predictor H
  forward : changeU a predictor H < cap a H.sum
  projection : cap a H.sum < (64/119)*changeProjected a H.sum
  drag : changeProjected a H.sum < (1/7)*(16*H.sum)
  upper : changeU a predictor H < (64/833)*(16*H.sum)

theorem strict_heat (w : Schedule a H) (ht : 0 < H.sum) : HeatOrder a H := by
  obtain ⟨hf,he,hb⟩ := strict_envelope w ht
  have hs := (seed_bounds a).1
  have hc := (exp_pos _).trans he
  have hp := predictor_cap w ht
  have hi := cap_projection (allowed_time w) ht
  have hj := projection_drag (allowed_time w) ht
  refine ⟨?_,?_,?_,hp,hi,hj,by linarith only [hp,hi,hj]⟩
  · have hh := heat_lt a (seed a) (mul_pos hs hc).le (mul_lt_of_lt_one_right hs hb)
    simpa only [heat,sub_self,mul_zero] using hh
  · exact heat_lt a _ (mul_pos hs (exp_pos _)).le (mul_lt_mul_of_pos_left he hs)
  exact heat_lt a _ (mul_pos hs (envelope w).positive).le (mul_lt_mul_of_pos_left hf hs)

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.scaled_cap
#print axioms Kasumi.BuriedFV.predictor_cap
#print axioms Kasumi.BuriedFV.cap_projection
#print axioms Kasumi.BuriedFV.projection_drag
#print axioms Kasumi.BuriedFV.strict_heat
