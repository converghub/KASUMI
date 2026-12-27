import FanScales

/-! Prescribe the squared slip and differentiate the signed square root on its entire positive domain. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

def lift (w : Buried.Field) (r : ℝ) (S d e : ℝ → ℝ → ℝ) : Field :=
  ⟨w,fun t x => r*√(S t x),
   fun t x => r*(e t x/(2*√(S t x))),
   fun t x => r*(d t x/(2*√(S t x)))⟩

variable (w : Buried.Field) (r : ℝ) (hr : r^2=1) (S d e : ℝ → ℝ → ℝ)
  {t x : ℝ} (hp : 0 < S t x)

include hr hp

theorem signed_square : ((lift w r S d e).a t x)^2 = S t x := by
  rw [lift]
  simp only [mul_pow,hr,one_mul,sq_sqrt hp.le]

theorem signed_product :
    (lift w r S d e).da t x*(lift w r S d e).a t x = d t x/2 := by
  have hh := sqrt_pos_of_pos hp
  simp only [lift]
  rw [mul_mul_mul_comm,←sq,hr,one_mul]
  field_simp
  ring

theorem lift_local (ht : 0 ≤ t) (l : Buried.Local w t x)
    (hs : HasDerivAt (fun y => S y x) (d t x-w.u t x*e t x) t)
    (hx : HasDerivAt (S t) (e t x) x)
    (hsrc : w.ρ t*d t x = -4*w.p*(2*w.ux t x+thin t))
    (hk : 2*pressure (lift w r S d e) t*(2*w.ux t x+thin t) =
      dragK (lift w r S d e) t x*((lift w r S d e).a t x)^2) :
    Local (lift w r S d e) t x := by
  have ha := signed_square w r hr S d e hp
  have hu : (lift w r S d e).a t x ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2≠0)] at ha
    exact hp.ne ha
  refine ⟨l,ht,?_,(hx.sqrt hp.ne').const_mul r,ha.symm ▸ hp,?_,hk⟩
  · convert (hs.sqrt hp.ne').const_mul r using 1
    simp only [lift]
    ring
  apply mul_right_cancel₀ hu
  rw [mul_assoc,signed_product w r hr S d e hp,mul_assoc,←sq,neg_mul,←hk]
  simp only [density,pressure,lift]
  linear_combination thin t / 2 * hsrc

end Kasumi.Fan
#print axioms Kasumi.Fan.signed_square
#print axioms Kasumi.Fan.signed_product
#print axioms Kasumi.Fan.lift_local
