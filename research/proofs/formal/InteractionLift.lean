import InteractionSeam
import InteractionContinuity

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

theorem lifted_contact (D B z t : ℝ) (E : I → EOS) (i : I) (m : Kind)
    (base : Buried.Field) (r r' : ℝ) (S S' d d' e e' : Scalar) (ha : base.u t 0 = 0) :
    stream (ray D) (E i) (value D B z (lift base r S d e) t 0 i) m =
    stream (ray D) (E i) (value D B z (lift base r' S' d' e') t 0 i) m :=
  seam D B z t E i m (lift base r S d e) (lift base r' S' d' e') (Eq.refl base.p) ha ha

theorem rear_contact (P : FlowData) (z : ℝ) (i : I) (m : Kind)
    (h : Admits a p) (r : ℝ) (t : ℝ) :
    stream (ray P.D) (g P.L P.hL i) (value P.D P.B z (rear h P.α r) t 0 i) m =
    stream (ray P.D) (g P.L P.hL i) (value P.D P.B z (rear h P.α 1) t 0 i) m := by
  unfold rear
  exact lifted_contact P.D P.B z t (g P.L P.hL) i m (Buried.middle h P.α)
    r 1 (fun t x => wake a p t (r*x)) (fun t x => wake a p t (1*x))
    (fun t _ => Fan.source (postT p) t) (fun t _ => Fan.source (postT p) t)
    (fun _ x => tangent a p (r*x)*r) (fun _ x => tangent a p (1*x)*1) (Eq.refl 0)

end Kasumi.Interaction
#print axioms Kasumi.Interaction.lifted_contact
#print axioms Kasumi.Interaction.rear_contact
