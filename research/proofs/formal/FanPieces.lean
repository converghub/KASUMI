import FanSquare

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

def outerLayer (r : ℝ) :=
  lift (Buried.ambient r) r (fun t _ => edge t) (fun _ _ => -12) (fun _ _ => 0)

def still (w : Buried.Field) (a : Range) (p r θ : ℝ) :=
  lift w r (fun t _ => cold a p θ t) (fun t _ => source θ t) (fun _ _ => 0)

variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))

def middle (α r : ℝ) :=
  lift (Buried.middle h α) r (fun t x => hot a p t (r*x))
    (fun t _ => source (postT p) t) (fun _ x => grad a p (r*x)*r)
def inlet (α r : ℝ) := still (Buried.inlet h α r) a p r (preT p)
def buffer (a : Range) (p α r : ℝ) := still (Buried.buffer a α r) a p r (1/guard a)

variable (α r : ℝ) (hr : r^2=1)

include hr ht
theorem outer_local (x : ℝ) : Local (outerLayer r) t x := by
  have hp : 0 < edge t := by linarith only [(edge_bound ht).1]
  refine lift_local _ r hr _ _ _ ?_ ht.1 ?_ ?_ ?_ ?_ ?_
  · exact hp
  · exact (Buried.ambient_local ht r x)
  · simpa using (((hasDerivAt_id' t).const_mul (12:ℝ)).const_sub 1)
  · exact hasDerivAt_const _ _
  · simp only [Buried.ambient]
    ring
  have he : (outerLayer r).a t x ^2 = edge t := by
    simp [outerLayer,middle,still,lift,mul_pow,hr,sq_sqrt hp.le]
  erw [dragK,outer_coeff (show ((outerLayer r).a t x)^2 ∈ Icc (1/4:ℝ) 1 from he.symm ▸ edge_bound ht)]
  simp only [outerLayer,lift,Buried.ambient]
  ring

include h
theorem quiet_local (w : Buried.Field) (x θ : ℝ)
    (l : Buried.Local w t x) (hu : w.ux t x = 0) (hw : w.ρ t*θ=w.p)
    (hl : 0 < θ) (hb : θ ≤ ceiling a) : Local (still w a p r θ) t x := by
  have hs := cold_floor h ht hl hb
  have hp : 0 < cold a p θ t := by linarith only [hs]
  refine lift_local _ r hr _ _ _ ?_ ht.1 ?_ ?_ ?_ ?_ ?_
  · exact hp
  · exact l
  · simpa only [mul_zero,sub_zero] using cold_change a p θ ht.1
  · exact hasDerivAt_const _ _
  · rw [hu,source]
    linear_combination -4*thin t*hw
  have he : (still w a p r θ).a t x^2=cold a p θ t := by
    simp [outerLayer,middle,still,lift,mul_pow,hr,sq_sqrt hp.le]
  erw [dragK,inner_coeff (hs.trans_eq he.symm),hu, mul_zero,zero_add]

theorem inlet_local (x : ℝ) : Local (inlet h α r) t x := by
  refine quiet_local h ht r hr _ x _ (Buried.uniform ..) rfl ?_ (preT_pos h) (preT_bound h)
  exact mul_div_cancel₀ _ (rho_pre (strong h)).ne'

theorem buffer_local (x : ℝ) : Local (buffer a p α r) t x := by
  refine quiet_local h ht r hr _ x _ (Buried.uniform ..) rfl ?_ (θ_guard a) (guard_bound a)
  exact mul_div_cancel₀ _ (guard_pos a).ne'

theorem middle_local (x : ℝ) (hx : 0 ≤ r*x) : Local (middle h α r) t x := by
  have hs := hot_floor h ht hx
  have hp : 0 < hot a p t (r*x) := by linarith only [hs]
  refine lift_local _ r hr _ _ _ ?_ ht.1 ?_ ?_ ?_ ?_ ?_
  · exact hp
  · exact (Buried.uniform ..)
  · simpa only [hot,Buried.middle,Buried.quiet,zero_mul,sub_zero] using
      ((cold_change a p (postT p) ht.1).add_const (4*jump p*log (mark a p (r*x))))
  · exact gradient h r x t hx
  · have hv : compressed p*postT p=p := mul_div_cancel₀ p (rho_post (strong h)).ne'
    simp only [Buried.middle,Buried.quiet,source]
    linear_combination -4*thin t*hv
  have he : (middle h α r).a t x^2=hot a p t (r*x) := by
    simp [outerLayer,middle,still,lift,mul_pow,hr,sq_sqrt hp.le]
  erw [dragK,inner_coeff (hs.trans_eq he.symm)]
  simp only [Buried.middle,Buried.quiet,mul_zero,zero_add]

end Kasumi.Fan
#print axioms Kasumi.Fan.outer_local
#print axioms Kasumi.Fan.quiet_local
#print axioms Kasumi.Fan.inlet_local
#print axioms Kasumi.Fan.buffer_local
#print axioms Kasumi.Fan.middle_local
