import InteractionVorticity
import FanChannels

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

def rawSensor (e : Event) : Channels :=
  sensor P.α e.1.1 (eventState P T ξ e) (fun i => curlAt (eventState P T ξ) i e)

def detector (e : Event) : Channels := channels (rawSensor P T ξ e)

def point (x : ℝ) := onSheet (geometry P) c r (BuriedWeak.fixed x) t u

variable (hr : r^2=1)
include hr

theorem neighborhood_left (hx : x < d.pos t) :
    ∀ᶠ e in 𝓝 (point P c r t u x), radialAt (geometry P) c r e < d.pos e.1.1 := by
  have ht : Continuous fun e : Event => d.pos e.1.1 :=
    (wall_cont d).comp continuous_fst.fst
  refine (radius_cont (geometry P) c r).continuousAt.eventually_lt
    (x₀:=point P c r t u x) ht.continuousAt ?_
  rw [point,radius_sheet _ _ _ _ _ _ hr]
  exact hx

theorem neighborhood_right (hx : d.pos t < x) :
    ∀ᶠ e in 𝓝 (point P c r t u x), d.pos e.1.1 < radialAt (geometry P) c r e := by
  have ht : Continuous fun e : Event => d.pos e.1.1 :=
    (wall_cont d).comp continuous_fst.fst
  refine ht.continuousAt.eventually_lt (x₀:=point P c r t u x)
    (radius_cont (geometry P) c r).continuousAt ?_
  rw [point,radius_sheet _ _ _ _ _ _ hr]
  exact hx

theorem local_representation (hx : x ∈ Ioo (0:ℝ) 2)
    (h : ∀ᶠ e in 𝓝 (point P (site ξ k.val) r t u x),
      active P (ok T k) r e.1.1 (radialAt (geometry P) (site ξ k.val) r e)=w) :
    eventState P T ξ =ᶠ[𝓝 (point P (site ξ k.val) r t u x)] lifted P (site ξ k.val) w := by
  filter_upwards [neighborhood_right P _ r (BuriedWeak.fixed 0) t u hr hx.1,
    neighborhood_left P _ r (BuriedWeak.fixed 2) t u hr hx.2,h] with e hl hu he
  rw [local_branch P T ξ k r e hr hl hu,he]

theorem point_reading (hx : x ∈ Ioo (0:ℝ) 2)
    (h : ∀ᶠ e in 𝓝 (point P (site ξ k.val) r t u x),
      active P (ok T k) r e.1.1 (radialAt (geometry P) (site ξ k.val) r e)=w)
    (hw : Fan.Local w t (r*x)) :
    rawSensor P T ξ (point P (site ξ k.val) r t u x) =
      readings P.D P.B u.2 P.α w t (r*x) := by
  have he := local_representation P T ξ k r t u hr hx h
  let e := point P (site ξ k.val) r t u x
  have hoff : offset (geometry P) (site ξ k.val) e = r*x := offset_sheet ..
  have hcurl (i : I) :
      curlAt (eventState P T ξ) i e =
      ShearLift.curl (physical P.D P.B u.2 w) t (r*x) i := by
    rw [curl_local he]
    change _ = ShearLift.curl (patch P.D P.B u.2 w) t (r*x) i
    rw [Fan.curl _ _ _ _ _ _ hw,branch_curl]
    · simp only [branch,point,offset_sheet]; rfl
    · rw [hoff]; exact hw.base.transverse
    rw [hoff]
    exact hw.slip_dx
  have hval : eventState P T ξ e = value P.D P.B u.2 w t (r*x) := he.eq_of_nhds.trans
    (on_sheet_field P _ r (BuriedWeak.fixed x) t u)
  change sensor P.α t (eventState P T ξ e) (fun i => curlAt (eventState P T ξ) i e) = _
  rw [hval,funext hcurl]
  rfl


theorem point_detector (hx : x ∈ Ioo (0:ℝ) 2)
    (h : ∀ᶠ e in 𝓝 (point P (site ξ k.val) r t u x),
      active P (ok T k) r e.1.1 (radialAt (geometry P) (site ξ k.val) r e)=w)
    (hw : Fan.Local w t (r*x)) :
    detector P T ξ (point P (site ξ k.val) r t u x) =
      channels (readings P.D P.B u.2 P.α w t (r*x)) := by
  rw [detector,point_reading P T ξ k r t u hr hx h hw]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.neighborhood_left
#print axioms Kasumi.Interaction.neighborhood_right
#print axioms Kasumi.Interaction.local_representation
#print axioms Kasumi.Interaction.point_reading
#print axioms Kasumi.Interaction.point_detector
