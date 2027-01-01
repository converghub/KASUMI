import free_body
import free_elastic
import free_tests
import free_virial

/-!
An ambient weak formulation on reference labels. The pressure law is p/J²
and the external load is p/λ⁶. The elastic stress acts on solid labels only.
Writing the external pressure as volume work avoids a boundary measure for
rough sets. Test fields are arbitrary C¹ functions of the current position.
-/
noncomputable section
namespace Kasumi.FreeBoundary
open Coupled hiding elastic
open Set MeasureTheory

def pair (u v : Vec) : ℝ := ∑ i, u i * v i
def sq (x : Vec) : ℝ := pair x x / 2

def spatial (f : Vec → Vec) (x : Vec) : Mat :=
  fun i j => fderiv ℝ f x (Pi.single j 1) i

theorem spatial_id (x : Vec) : spatial id x = eye := by
  funext i j
  simp [spatial,eye,Pi.single_apply,eq_comm]

theorem trace_eye : trace eye = 3 := by
  simp [trace,eye,Fin.sum_univ_three]

def exterior (p c t : ℝ) := p / dilation c t ^ 6
def Body.base (b : Body) := ∫ _ : Vec, b.pressure ∂b.vol

structure Motion where
  pos : ℝ → Vec → Vec
  vel : ℝ → Vec → Vec

namespace Motion
variable (m : Motion) (b : Body) (c t : ℝ)

def F := Evolve.Solid.gradient m.pos
def J (t : ℝ) (x : Vec) := jac (m.F t x)
def strain (t : ℝ) (x : Vec) := elastic (m.F t x)
def compression (b : Body) (t : ℝ) (x : Vec) := b.pressure / m.J t x
def ambient (b : Body) (c t : ℝ) (x : Vec) := exterior b.pressure c t * m.J t x

def inertia (b : Body) (t : ℝ) := ∫ x, sq (m.pos t x) ∂b.mass
def moment (b : Body) (t : ℝ) := ∫ x, pair (m.vel t x) (m.pos t x) ∂b.mass
def kinetic (b : Body) (t : ℝ) := ∫ x, sq (m.vel t x) ∂b.mass
def stored (b : Body) (t : ℝ) := ∫ x, m.strain t x ∂b.shear
def internal (b : Body) (t : ℝ) := ∫ x, m.compression b t x ∂b.vol
def load (b : Body) (c t : ℝ) := ∫ x, m.ambient b c t x ∂b.vol
def total (b : Body) (c t : ℝ) :=
  m.kinetic b t + m.stored b t + m.internal b t + m.load b c t
def gap (b : Body) (c : ℝ) := relative c b.base (m.inertia b) (m.moment b) (m.total b c)

def transport (f : Vec → Vec) (t : ℝ) (x : Vec) :=
  pair (m.vel t x) (fderiv ℝ f (m.pos t x) (m.vel t x))

def tension (f : Vec → Vec) (t : ℝ) (x : Vec) :=
  work (m.F t x) (spatial f (m.pos t x))

def traction (b : Body) (c : ℝ) (f : Vec → Vec) (t : ℝ) (x : Vec) :=
  (m.compression b t x - m.ambient b c t x) * trace (spatial f (m.pos t x))

def Mass (b : Body) (t : ℝ) :=
  ∀ f : Vec → ℝ, ContDiff ℝ 1 f →
    HasDerivAt (fun s => ∫ x, f (m.pos s x) ∂b.mass)
      (∫ x, fderiv ℝ f (m.pos t x) (m.vel t x) ∂b.mass) t

def Momentum (b : Body) (c t : ℝ) :=
  ∀ f : Vec → Vec, ContDiff ℝ 1 f →
    Integrable (m.tension f t) b.shear ∧ Integrable (m.traction b c f t) b.vol ∧
    HasDerivAt (fun s => ∫ x, pair (m.vel s x) (f (m.pos s x)) ∂b.mass)
      ((∫ x, m.transport f t x ∂b.mass) - (∫ x, m.tension f t x ∂b.shear) +
        ∫ x, m.traction b c f t x ∂b.vol) t

/-- All kinematic and constitutive inputs refer to the same material map.
The comparison class is not restricted to affine motion. -/
structure Regular (b : Body) (c t : ℝ) : Prop where
  position : Continuous (m.pos t)
  velocity : Continuous (m.vel t)
  kinematic : ∀ x ∈ b.region, HasDerivAt (fun s => m.pos s x) (m.vel t x) t
  orientation : ∀ᵐ x ∂b.vol, 0 < m.J t x
  strain : Integrable (m.strain t) b.shear
  compress : Integrable (m.compression b t) b.vol
  outside : Integrable (m.ambient b c t) b.vol

structure Balance (b : Body) (c T ε : ℝ) : Prop where
  regular : ∀ t ∈ Icc 0 T, m.Regular b c t
  mass : ∀ t ∈ Icc 0 T, m.Mass b t
  momentum : ∀ t ∈ Icc 0 T, m.Momentum b c t
  energy : ∀ t ∈ Icc 0 T, ∃ v, HasDerivAt (m.total b c) v t ∧
    v ≤ -6 * rate c t * m.load b c t + ε

structure Solution (b : Body) (c T : ℝ) : Prop extends m.Balance b c T 0 where
  start : ∀ x ∈ b.region, m.pos 0 x = x
  speed : ∀ x ∈ b.region, m.vel 0 x = c • x

end Motion
end Kasumi.FreeBoundary
end
#print axioms Kasumi.FreeBoundary.spatial_id
#print axioms Kasumi.FreeBoundary.trace_eye
