import FanJet

/-! The original normal motion and mass coordinate are reused. Here the common tangential velocity expands along coordinate 2 and the slip is in coordinate 1. -/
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
open EulerRay MovingPatch
open PhaseAffine (dot)

structure Field where
  base : Buried.Field
  a : ℝ → ℝ → ℝ
  ax : ℝ → ℝ → ℝ
  da : ℝ → ℝ → ℝ

def density (w : Field) (t : ℝ) := w.base.ρ t*thin t
def pressure (w : Field) (t : ℝ) := w.base.p*thin t
def dragK (w : Field) (t x : ℝ) := coeff t (pressure w t) (w.a t x)

theorem density_pos (w : Field) (t : ℝ) : 0 < density w t :=
  mul_pos (w.base.density t) (thin_pos t)
theorem pressure_pos (w : Field) (t : ℝ) : 0 < pressure w t :=
  mul_pos w.base.pressure (thin_pos t)
theorem dragK_pos (w : Field) (t x : ℝ) : 0 < dragK w t x :=
  coeff_pos (pressure_pos w t)

structure Local (w : Field) (t x : ℝ) : Prop where
  base : Buried.Local w.base t x
  allowed : 0 ≤ t
  slip_dt : HasDerivAt (fun u => w.a u x) (w.da t x-w.base.u t x*w.ax t x) t
  slip_dx : HasDerivAt (w.a t) (w.ax t x) x
  active : 0 < (w.a t x)^2
  resistance : density w t*w.da t x = -dragK w t x*w.a t x
  work : 2*pressure w t*(2*w.base.ux t x+thin t) = dragK w t x*(w.a t x)^2

variable (D B z : ℝ) (w : Field) (t x : ℝ)

def value := state (density_pos w t) (pressure_pos w t)
  (D+w.base.u t x) B ((z+w.base.v t x)*thin t) (w.a t x)
def across (d : A) (l : ℝ) := value D B (if d=0 then z else z+l) w t x

def timeRate (i : I) : V → ℝ :=
  ![-w.base.u t x*w.base.ux t x,s i*(w.da t x-w.base.u t x*w.ax t x),
    -w.base.u t x*w.base.vx t x*thin t+(z+w.base.v t x)*(-thin t*thin t)]
def alongRate (i : I) : V → ℝ := ![w.base.ux t x,s i*w.ax t x,w.base.vx t x*thin t]
def crossRate (d : A) : V → ℝ := ![0,0,if d=0 then 0 else thin t]
def jets (d : Slots A) (i : I) :=
  let n := slot (frame (planar D)) t d
  let q := value D B z w t x i
  match d with
  | none => fluxJet n q (-q.ρ*(w.base.ux t x+thin t)) (-q.p*thin t) (timeRate z w t x i)
  | some none => fluxJet n q 0 0 (alongRate w t x i)
  | some (some c) => fluxJet n q 0 0 (crossRate t c)

def patch : Patch I V A :=
  ⟨value D B z w, fun t x => link t (value D B z w t x),fun _ _ => Buried.mix,
   jets D B z w,across D B z w⟩

theorem same (d : A) : across D B z w t x d 0 = value D B z w t x := by
  simp [across]

theorem generation : MovingPatch.drag (patch D B z w) t x = 2*dragK w t x*(w.a t x)^2 :=
  sum_heat ..

theorem friction_strict (l : Local w t x) : 0 < MovingPatch.drag (patch D B z w) t x := by
  rw [generation]
  exact mul_pos (mul_pos (by norm_num) (dragK_pos ..)) l.active

end Kasumi.Fan
#print axioms Kasumi.Fan.density_pos
#print axioms Kasumi.Fan.pressure_pos
#print axioms Kasumi.Fan.dragK_pos
#print axioms Kasumi.Fan.same
#print axioms Kasumi.Fan.generation
#print axioms Kasumi.Fan.friction_strict
