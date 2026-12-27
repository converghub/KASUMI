import InteractionDetector
import InteractionOpenPiece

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


def level (p : ℝ) : Channels := (share (compressed p),residual (compressed p))
def sight (t : ℝ) (u : Cross) (f : Channels → ℝ) (X : ℝ) :=
  f (detector P T ξ ((t,X),u))

variable (ha : P.α≠0) (ht : t ∈ times a) (f : Channels → ℝ) (hf : f 0=0)
include ha ht hf

theorem side_sensor (hr : r^2=1) :
    IntegralAt (fun x => f (detector P T ξ (point P (site ξ k.val) r t u x))) 0 2
      (core a (T.points.get k) t * f (level (T.points.get k))) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Buried.partition (ok T k) ht
  let F := fun x => f (detector P T ξ (point P (site ξ k.val) r t u x))
  have g₁ := open_plateau (c:=f (level (T.points.get k))) (f:=F) h₁.le
    (fun x hx => congrArg f (core_detector P T ξ k r t u hr ht ha hx))
  have g₂ := open_plateau (c:=0) (f:=F) h₂.le
    (fun x hx => (congrArg f (fore_detector P T ξ k r t u hr ht hx)).trans hf)
  have g₃ := open_plateau (c:=0) (f:=F) h₃.le
    (fun x hx => (congrArg f (mid_detector P T ξ k r t u hr ht hx)).trans hf)
  have g₄ := open_plateau (c:=0) (f:=F) h₄.le
    (fun x hx => (congrArg f (far_detector P T ξ k r t u hr ht hx)).trans hf)
  simpa only [mul_zero,add_zero,sub_zero] using adjacent (adjacent (adjacent g₁ g₂) g₃) g₄

theorem sensor_tile :
    IntegralAt (sight P T ξ t u f)
      (boundary ξ P.D t k.val) (boundary ξ P.D t (k.val+1))
      (2*core a (T.points.get k) t*f (level (T.points.get k))) := by
  let c := site ξ k.val
  have hl : IntegralAt (sight P T ξ t u f) (c+P.D*t-2) (c+P.D*t)
      (core a (T.points.get k) t*f (level (T.points.get k))) := by
    apply integral_congr_on (by linarith)
      (reflected (side_sensor P T ξ k (-1) t u ha ht f hf (by norm_num)) (c+P.D*t))
    intro X _
    simp only [sight,point,onSheet,geometry,BuriedWeak.fixed,lab,c,neg_one_mul,neg_sub,add_sub_cancel]
  have hr : IntegralAt (sight P T ξ t u f) (c+P.D*t) (c+P.D*t+2)
      (core a (T.points.get k) t*f (level (T.points.get k))) := by
    apply integral_congr_on (by linarith)
      (shifted (side_sensor P T ξ k 1 t u ha ht f hf (by norm_num)) (c+P.D*t))
    intro X _
    simp only [sight,point,onSheet,geometry,BuriedWeak.fixed,lab,c,one_mul,add_sub_cancel]
  rw [←edge_left,←edge_right,mul_assoc,two_mul]
  exact adjacent hl hr

theorem sensor_section :
    IntegralAt (sight P T ξ t u f) (ξ+P.D*t) (finish T ξ+P.D*t)
      (∑ k : Index T, 2*core a (T.points.get k) t*f (level (T.points.get k))) :=
  concatenate ξ P.D t _ _ _ fun k => sensor_tile P T ξ k t u ha ht f hf

end Kasumi.Interaction
#print axioms Kasumi.Interaction.side_sensor
#print axioms Kasumi.Interaction.sensor_tile
#print axioms Kasumi.Interaction.sensor_section
