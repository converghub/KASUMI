import InteractionMarker
import BuriedWeakGlobal

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Real

def calm (a : Range) (p θ t : ℝ) := seed a p + 4*θ*log (thin t)
def wake (a : Range) (p t u : ℝ) := calm a p (postT p) t + 4*jump p*log (label a p u)
def tangent (a : Range) (p u : ℝ) := 4*jump p*(slope a p u/label a p u)

theorem calm_change (a : Range) (p θ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (calm a p θ) (Fan.source θ t) t := by
  convert ((((Buried.density_change ht).log (thin_pos t).ne').const_mul (4*θ)).const_add
    (seed a p)) using 1
  rw [Fan.source,mul_div_cancel_right₀ _ (thin_pos t).ne']
  ring

theorem calm_same (a : Range) (p θ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    calm a p θ t = cold a p θ t := by
  rw [calm,cold,density_thin ht,Fan.span,log_inv]
  ring

theorem calm_cont (a : Range) (p θ : ℝ) : Continuous (calm a p θ) :=
  continuous_const.add (continuous_const.mul
    (continuous_thin.log (fun t => (thin_pos t).ne')))

theorem wake_cont (a : Range) (p : ℝ) : Continuous (Function.uncurry (wake a p)) :=
  ((calm_cont a p (postT p)).comp continuous_fst).add
    (continuous_const.mul (((label_cont a p).log
      (fun x => (label_pos a p x).ne')).comp continuous_snd))

theorem wake_grad (a : Range) (p r x t : ℝ) :
    HasDerivAt (fun u => wake a p t (r*u)) (tangent a p (r*x)*r) x := by
  have hd := (label_deriv a p (r*x)).comp x ((hasDerivAt_id' x).const_mul r)
  convert (((hd.log (label_pos a p (r*x)).ne').const_mul (4*jump p)).const_add
    (calm a p (postT p) t)) using 1
  simp only [tangent,Function.comp_apply]
  ring

variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ times a)

include h ht

theorem wake_same {x : ℝ} (hx : 0 ≤ x) :
    wake a p t x = hot a p t x ∧ tangent a p x = grad a p x := by
  simp [wake,tangent,calm_same a p _ ht.1,(label_same h hx).1,(label_same h hx).2,hot,grad]

theorem wake_floor (u : ℝ) : 2 ≤ wake a p t u := by
  have he := mul_le_mul_of_nonneg_left (log_lower (label_lower a p u)) (jump_pos h).le
  have hh : jump p ≤ ceiling a := by unfold jump; linarith only [preT_pos h,postT_bound h]
  rw [wake,calm_same a p _ ht.1]
  linarith only [ceiling_pos a,cold_bound h ht (postT_pos h) (postT_bound h),he,hh]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.calm_change
#print axioms Kasumi.Interaction.calm_same
#print axioms Kasumi.Interaction.calm_cont
#print axioms Kasumi.Interaction.wake_cont
#print axioms Kasumi.Interaction.wake_grad
#print axioms Kasumi.Interaction.wake_same
#print axioms Kasumi.Interaction.wake_floor
