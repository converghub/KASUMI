import BuriedJet

/-! Smooth pieces in one shock train. The normal velocity is measured in the translating cell frame, state velocities in the laboratory frame. -/
noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
open EulerRay MovingPatch
open PhaseAffine (dot)
variable (D : ℝ) (b : ℝ → ℝ) (y : ℝ)

structure Field where
  ρ : ℝ → ℝ
  p : ℝ
  density : ∀ t, 0 < ρ t
  pressure : 0 < p
  u : ℝ → ℝ → ℝ
  v : ℝ → ℝ → ℝ
  a : ℝ → ℝ
  ux : ℝ → ℝ → ℝ
  vx : ℝ → ℝ → ℝ
  da : ℝ → ℝ

structure Local (w : Field) (t x : ℝ) : Prop where
  density : HasDerivAt w.ρ (-w.ρ t*w.ux t x) t
  normal : HasDerivAt (fun r => w.u r x) (-w.u t x*w.ux t x) t
  carried : HasDerivAt (fun r => w.v r x) (-w.u t x*w.vx t x) t
  amplitude : HasDerivAt w.a (w.da t) t
  longitudinal : HasDerivAt (w.u t) (w.ux t x) x
  transverse : HasDerivAt (w.v t) (w.vx t x) x
  force : w.ρ t*w.da t = -coeff (w.a t)*w.a t
  work : 4*w.p*w.ux t x = coeff (w.a t)*w.a t^2

variable (w : Field) (t x : ℝ)
def value := state (w.density t) w.pressure (D+w.u t x) (b y + w.v t x) (w.a t)
def across (z : A) (l : ℝ) := value D b (if z=0 then y else y+l) w t x

def timeRate (i : I) : V → ℝ :=
  ![-w.u t x*w.ux t x, -w.u t x*w.vx t x + s i*w.da t,0]
def alongRate : V → ℝ := ![w.ux t x,w.vx t x,0]
def crossRate (z : A) : V → ℝ := ![0,if z=0 then 0 else deriv b y,0]
def jets (z : Slots A) (i : I) :=
  let dir := slot (frame (planar D)) t z
  let q := value D b y w t x i
  match z with
  | none => fluxJet dir q (j i*(-w.ρ t*w.ux t x)) (timeRate w t x i)
  | some none => fluxJet dir q 0 (alongRate w t x)
  | some (some a) => fluxJet dir q 0 (crossRate b y a)

def patch (w : Field) : Patch I V A :=
  ⟨value D b y w, fun t x => link (value D b y w t x),fun _ _ => mix,
   jets D b y w,across D b y w⟩

theorem same (c : A) : across D b y w t x c 0 = value D b y w t x := by
  simp [across]

theorem slip (i : I) :
    (value D b y w t x i).v 1 = b y + w.v t x + s i*w.a t := rfl

theorem law : (patch D b y w).k t x = SlipLink.resistance (coeff (w.a t)) 1 :=
  fixed _ _ _ _ _

theorem generation :
    MovingPatch.drag (patch D b y w) t x = 2*coeff (w.a t)*w.a t^2 :=
  sum_heat _ _ _ _ _

end Kasumi.Buried
#print axioms Kasumi.Buried.same
#print axioms Kasumi.Buried.slip
#print axioms Kasumi.Buried.law
#print axioms Kasumi.Buried.generation
