import InteractionCurl
import InteractionPhysical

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

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

open Filter Topology
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ) (k : Index T)
    (c r : ℝ) (d : Wall) (t : ℝ) (u : Cross)


theorem tangent_cont (a : Range) (p : ℝ) : Continuous (tangent a p) :=
  continuous_const.mul ((slope_cont a p).div (label_cont a p) fun x => (label_pos a p x).ne')

variable (h : Admits a p) (i : I)

theorem fore_deriv (e : Event) :
    curlAt (lifted P c (fore h P.α r)) i e = branch P c (fore h P.α r) i e := by
  apply branch_curl
  · exact (Buried.uniform ..).transverse
  simp only [fore,frozen,lift,zero_div,mul_zero]
  exact hasDerivAt_const _ _

theorem rear_deriv (e : Event) (he : 0 < wake a p e.1.1 (radialAt (geometry P) c r e)) :
    curlAt (lifted P c (rear h P.α r)) i e = branch P c (rear h P.α r) i e := by
  apply branch_curl
  · exact (Buried.uniform ..).transverse
  exact ((wake_grad a p r (offset (geometry P) c e) e.1.1).sqrt he.ne').const_mul r

theorem fore_vary : Continuous (branch P c (fore h P.α r) i) := by
  apply continuous_pi
  intro l
  fin_cases l
  · exact continuous_const
  · exact (continuous_const.mul (continuous_thin.comp continuous_fst.fst)).neg
  simp only [branch,fore,frozen,lift,zero_div,mul_zero,Matrix.cons_val_two]
  exact continuous_const

theorem rear_vary (e : Event) (he : 0 < wake a p e.1.1 (radialAt (geometry P) c r e)) :
    ContinuousAt (branch P c (rear h P.α r) i) e := by
  have hr := radius_cont (geometry P) c r
  have ht := (wake_cont a p).comp (continuous_fst.fst.prodMk hr)
  apply continuousAt_pi.mpr
  intro l
  fin_cases l
  · exact continuousAt_const
  · exact (continuous_const.mul (continuous_thin.comp continuous_fst.fst)).neg.continuousAt
  have hg := ((tangent_cont a p).comp hr).mul (continuous_const (y:=r))
  exact continuousAt_const.mul (continuousAt_const.mul
    (hg.continuousAt.div (continuousAt_const.mul ht.sqrt.continuousAt)
    (mul_pos (by norm_num) (Real.sqrt_pos_of_pos he)).ne'))

variable (hr : r^2=1) (ht : t ∈ times a)
include hr ht

theorem rear_side :
    Tendsto (curlAt (eventState P T ξ) i)
      (approach (geometry P) (site ξ k.val) r (BuriedWeak.shock a (T.points.get k)) t u (-1))
      (𝓝 (ShearLift.curl (physical P.D P.B u.2 (middle (ok T k) P.α r))
        t (r*core a (T.points.get k) t) i)) := by
  let e₀ := onSheet (geometry P) (site ξ k.val) r (BuriedWeak.shock a (T.points.get k)) t u
  have hv : 0 < wake a (T.points.get k) e₀.1.1 (radialAt (geometry P) (site ξ k.val) r e₀) :=
    lt_of_lt_of_le (by norm_num) (wake_floor (ok T k) ht _)
  have he := ((wake_cont a (T.points.get k)).comp
    (continuous_fst.fst.prodMk (radius_cont (geometry P) (site ξ k.val) r))).continuousAt
    (x:=e₀) |>.eventually (lt_mem_nhds hv)
  have hs := (shock_sides P T ξ k r t u hr ht).1
  have hc := curl_limit P T ξ k r _ t u i hs
    (he.mono fun e hp => rear_deriv P _ r (ok T k) i e hp)
    (rear_vary P _ r (ok T k) i _ hv)
  have hh := core_sign (ok T k) ht r hr
  have ha := (rear_derivatives (ok T k) P.α r hh ht).1
  simp only [BuriedWeak.shock,ha] at hc
  change Tendsto _ _ (𝓝 (ShearLift.curl (patch P.D P.B u.2 (middle (ok T k) P.α r)) _ _ i))
  rw [Fan.curl _ _ _ _ _ _ (middle_local (ok T k) ht P.α r hr _ hh)]
  exact hc

theorem fore_side :
    Tendsto (curlAt (eventState P T ξ) i)
      (approach (geometry P) (site ξ k.val) r (BuriedWeak.shock a (T.points.get k)) t u 1)
      (𝓝 (ShearLift.curl (physical P.D P.B u.2 (inlet (ok T k) P.α r))
        t (r*core a (T.points.get k) t) i)) := by
  have hs := (shock_sides P T ξ k r t u hr ht).2
  have hc := curl_limit P T ξ k r _ t u i hs
    (Eventually.of_forall (fore_deriv P _ r (ok T k) i))
    (fore_vary P _ r (ok T k) i).continuousAt
  change Tendsto _ _ (𝓝 (ShearLift.curl (patch P.D P.B u.2 (inlet (ok T k) P.α r)) _ _ i))
  rw [Fan.curl _ _ _ _ _ _ (inlet_local (ok T k) ht P.α r hr _)]
  simpa only [BuriedWeak.shock,fore,frozen,lift,inlet,still,zero_div,mul_zero] using hc

end Kasumi.Interaction
#print axioms Kasumi.Interaction.tangent_cont
#print axioms Kasumi.Interaction.fore_deriv
#print axioms Kasumi.Interaction.rear_deriv
#print axioms Kasumi.Interaction.fore_vary
#print axioms Kasumi.Interaction.rear_vary
#print axioms Kasumi.Interaction.rear_side
#print axioms Kasumi.Interaction.fore_side
