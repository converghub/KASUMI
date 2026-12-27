import InteractionTransverse
import BuriedWeakAxes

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

variable (P : FlowData) (i : I) (m : Kind) (φ : Test4) (B : Rect)

def flux (n : Axis V) (t : ℝ) (w : Fan.Field) (x z : ℝ) :=
  stream n (g P.L P.hL i) (value P.D P.B z w t x i) m

def density4 (t X : ℝ) (w : Fan.Field) (x : ℝ) (u : Cross) :=
  flux P i m (EulerRay.time V) t w x u.2 * φ.val ((t,X),u)

def normal4 (t X : ℝ) (w : Fan.Field) (x : ℝ) (u : Cross) :=
  flux P i m (EulerRay.time V) t w x u.2 * partialAt φ τ ((t,X),u) +
  flux P i m (ray 0) t w x u.2 * partialAt φ ex ((t,X),u) +
  (current P.D P.B u.2 P.L P.hL i m w).S t x * φ.val ((t,X),u)

def interior4 (t X : ℝ) (w : Fan.Field) (x : ℝ) (u : Cross) :=
  flux P i m (EulerRay.time V) t w x u.2 * partialAt φ τ ((t,X),u) +
  flux P i m (ray 0) t w x u.2 * partialAt φ ex ((t,X),u) +
  rhs (g P.L P.hL) (value P.D P.B u.2 w t x) (w.base.ux t x+thin t) i m * φ.val ((t,X),u) +
  flux P i m yAxis t w x u.2 * partialAt φ ey ((t,X),u) +
  flux P i m zAxis t w x u.2 * partialAt φ ez ((t,X),u)

def faces4 (t X : ℝ) (w : Fan.Field) (x : ℝ) :=
  yJump B φ t X (flux P i m yAxis t w x) + zBoundary B φ t X (flux P i m zAxis t w x)

def inventory (t X : ℝ) (w : Fan.Field) (x : ℝ) :=
  BuriedWeak.across B (density4 P i m φ t X w x)
def production (t X : ℝ) (w : Fan.Field) (x : ℝ) :=
  BuriedWeak.across B (interior4 P i m φ t X w x)
def net (t X : ℝ) (w : Fan.Field) (x : ℝ) :=
  production P i m φ B t X w x - faces4 P i m φ B t X w x

theorem density_slice (c r : ℝ) (u : Cross) :
    density4 P i m φ t (lab P.D c r t x) w (r*x) u =
      (current P.D P.B u.2 P.L P.hL i m w).U t (r*x) *
        (restrict φ u).val t (lab P.D c r t x) := rfl

theorem normal_slice (c r : ℝ) (u : Cross) :
    normal4 P i m φ t (lab P.D c r t x) w (r*x) u =
    integrand P.D c r (restrict φ u) (current P.D P.B u.2 P.L P.hL i m w) t x :=
  by
    have h := lab_flux P.D (g P.L P.hL i) (value P.D P.B u.2 w t (r*x) i) m
    simp only [integrand,current,h,normal4,flux,BuriedWeak.restrict]

theorem lateral_identity (t X x : ℝ) (w : Fan.Field) (u : Cross) :
    interior4 P i m φ t X w x u =
      normal4 P i m φ t X w x u + flux P i m yAxis t w x u.2 * partialAt φ ey ((t,X),u) +
        (zRate P.D P.B u.2 P.L P.hL i m w t x * φ.val ((t,X),u) +
         flux P i m zAxis t w x u.2 * partialAt φ ez ((t,X),u)) := by
  simp only [interior4,normal4,current]
  ring

end Kasumi.Interaction
#print axioms Kasumi.Interaction.density_slice
#print axioms Kasumi.Interaction.normal_slice
#print axioms Kasumi.Interaction.lateral_identity
