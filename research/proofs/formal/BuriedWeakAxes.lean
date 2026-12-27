import BuriedWeakSourceCont

/-! Cartesian test densities in the laboratory frame. X denotes the laboratory location, x the signed tiling coordinate. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

variable (P : Setup) (i : I) (m : Kind) (φ : Test4) (B : Rect)

def yAxis : Axis V := ⟨![0,1,0],0⟩
def zAxis : Axis V := ⟨![0,0,1],0⟩

theorem axes (D : ℝ) :
    (frame (planar D)).tangent 0 = yAxis ∧ (frame (planar D)).tangent 1 = zAxis :=
  ⟨rfl,rfl⟩

def flux (n : Axis V) (t : ℝ) (w : Buried.Field) (x z : ℝ) :=
  stream n (g P.L P.hL i) (value P.D P.b z w t x i) m

def wallZ (w : Buried.Field) :=
  match m with
  | .momentum k => (j i*w.p-P.L i)*zAxis.ν k
  | _ => 0

theorem flux_z (z : ℝ) : flux P i m zAxis t w x z = wallZ P i m w := by
  cases m <;>
    simp [wallZ,flux,stream,EulerRay.mass,EulerRay.mom,EulerRay.total,EulerRay.inside,
      FrontHeat.flux,FrontHeat.entropyFlux,FrontHeat.p,NormalTrace.j,NormalTrace.u,
      zAxis,Fin.sum_univ_three,value,state,g]

def density4 (t X : ℝ) (w : Buried.Field) (x : ℝ) (u : Cross) :=
  flux P i m (EulerRay.time V) t w x u.2 * φ.val ((t,X),u)

def normal4 (t X : ℝ) (w : Buried.Field) (x : ℝ) (u : Cross) :=
  flux P i m (EulerRay.time V) t w x u.2 * partialAt φ τ ((t,X),u) +
  flux P i m (ray 0) t w x u.2 * partialAt φ ex ((t,X),u) +
  source (g P.L P.hL) (value P.D P.b u.2 w t x) (w.ux t x) i m * φ.val ((t,X),u)

def interior4 (t X : ℝ) (w : Buried.Field) (x : ℝ) (u : Cross) :=
  normal4 P i m φ t X w x u +
  flux P i m yAxis t w x u.2 * partialAt φ ey ((t,X),u) +
  flux P i m zAxis t w x u.2 * partialAt φ ez ((t,X),u)

def faces4 (t X : ℝ) (w : Buried.Field) (x : ℝ) :=
  yJump B φ t X (flux P i m yAxis t w x) + zJump B φ t X (wallZ P i m w)

def inventory (t X : ℝ) (w : Buried.Field) (x : ℝ) :=
  BuriedWeak.across B (density4 P i m φ t X w x)
def production (t X : ℝ) (w : Buried.Field) (x : ℝ) :=
  BuriedWeak.across B (interior4 P i m φ t X w x)
def net (t X : ℝ) (w : Buried.Field) (x : ℝ) :=
  production P i m φ B t X w x - faces4 P i m φ B t X w x

theorem density_slice (c r : ℝ) (u : Cross) :
    density4 P i m φ t (lab P.D c r t x) w (r*x) u =
      (flow P.D P.b u.2 P.L P.hL i m w).U t (r*x) *
        (restrict φ u).val t (lab P.D c r t x) := rfl

theorem normal_slice (c r : ℝ) (u : Cross) :
    normal4 P i m φ t (lab P.D c r t x) w (r*x) u =
    integrand P.D c r (restrict φ u) (flow P.D P.b u.2 P.L P.hL i m w) t x :=
  by rw [laboratory_integrand]; rfl

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.axes
#print axioms Kasumi.BuriedWeak.flux_z
#print axioms Kasumi.BuriedWeak.density_slice
#print axioms Kasumi.BuriedWeak.normal_slice
