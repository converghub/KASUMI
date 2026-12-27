import InteractionSquare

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

def frozen (w : Buried.Field) (a : Range) (p r θ : ℝ) :=
  lift w r (fun t _ => calm a p θ t) (fun t _ => Fan.source θ t) (fun _ _ => 0)

variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))

def rear (α r : ℝ) :=
  lift (Buried.middle h α) r (fun t x => wake a p t (r*x))
    (fun t _ => Fan.source (postT p) t) (fun _ x => tangent a p (r*x)*r)
def fore (α r : ℝ) := frozen (Buried.inlet h α r) a p r (preT p)
def mid (a : Range) (p α r : ℝ) := frozen (Buried.buffer a α r) a p r (1/guard a)

variable (α r : ℝ) (hr : r^2=1)

include hr ht
include h
theorem frozen_local (w : Buried.Field) (x θ : ℝ)
    (l : Buried.Local w t x) (hu : w.ux t x = 0) (hw : w.ρ t*θ=w.p)
    (hl : 0 < θ) (hb : θ ≤ ceiling a) : Local (frozen w a p r θ) t x := by
  have hs : 2 ≤ calm a p θ t := (calm_same a p θ ht.1).symm ▸ cold_floor h ht hl hb
  have hp : 0 < calm a p θ t := by linarith only [hs]
  refine lift_local _ r hr _ _ _ ?_ ht.1 ?_ ?_ ?_ ?_ ?_
  · exact hp
  · exact l
  · simpa only [mul_zero,sub_zero] using calm_change a p θ ht.1
  · exact hasDerivAt_const _ _
  · rw [hu,Fan.source]
    linear_combination -4*thin t*hw
  have he : (frozen w a p r θ).a t x^2=calm a p θ t := by
    simp [outerLayer,rear,frozen,lift,mul_pow,hr,sq_sqrt hp.le]
  erw [dragK,inner_coeff (hs.trans_eq he.symm),hu, mul_zero,zero_add]

theorem fore_local (x : ℝ) : Local (fore h α r) t x := by
  refine frozen_local h ht r hr _ x _ (Buried.uniform ..) rfl ?_ (preT_pos h) (preT_bound h)
  exact mul_div_cancel₀ _ (rho_pre (strong h)).ne'

theorem mid_local (x : ℝ) : Local (mid a p α r) t x := by
  refine frozen_local h ht r hr _ x _ (Buried.uniform ..) rfl ?_ (θ_guard a) (guard_bound a)
  exact mul_div_cancel₀ _ (guard_pos a).ne'

theorem rear_local (x : ℝ) : Local (rear h α r) t x := by
  have hs := wake_floor h ht (r*x)
  have hp : 0 < wake a p t (r*x) := by linarith only [hs]
  refine lift_local _ r hr _ _ _ ?_ ht.1 ?_ ?_ ?_ ?_ ?_
  · exact hp
  · exact (Buried.uniform ..)
  · simpa only [wake,Buried.middle,Buried.quiet,zero_mul,sub_zero] using
      ((calm_change a p (postT p) ht.1).add_const (4*jump p*log (label a p (r*x))))
  · exact wake_grad a p r x t
  · have hv : compressed p*postT p=p := mul_div_cancel₀ p (rho_post (strong h)).ne'
    simp only [Buried.middle,Buried.quiet,Fan.source]
    linear_combination -4*thin t*hv
  have he : (rear h α r).a t x^2=wake a p t (r*x) := by
    simp [outerLayer,rear,frozen,lift,mul_pow,hr,sq_sqrt hp.le]
  erw [dragK,inner_coeff (hs.trans_eq he.symm)]
  simp only [Buried.middle,Buried.quiet,mul_zero,zero_add]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.frozen_local
#print axioms Kasumi.Interaction.fore_local
#print axioms Kasumi.Interaction.mid_local
#print axioms Kasumi.Interaction.rear_local
