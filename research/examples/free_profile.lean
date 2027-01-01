import free_transport

/-! Free flight with a nonuniform drift. The drift is constant on its
own lines, has zero divergence and its line shifts preserve volume.
The scalar tests in the expanding frame are ordinary moving probes
of the same mass and momentum equations. -/
noncomputable section
namespace Kasumi.FreeBoundary
open Coupled hiding elastic
open Set MeasureTheory

structure Drift where
  U : Vec → Vec
  smooth : ContDiff ℝ 1 U
  shift : ∀ x : Vec, ∀ a : ℝ, U (x + a • U x) = U x
  div : ∀ x, trace (spatial U x) = 0
  unit : ∀ x, ∀ a : ℝ, jac (eye + a • spatial U x) = 1

namespace Drift
variable (d : Drift)
def launch (c : ℝ) (x : Vec) := c • x + d.U x
def flight (c : ℝ) : Motion :=
  ⟨fun t x => dilation c t • x + t • d.U x,fun _ => d.launch c⟩

def quiet (b : Body) : Prop :=
  closure b.solid ⊆ interior {y | spatial d.U y = 0}

theorem along (x : Vec) : fderiv ℝ d.U x (d.U x) = 0 := by
  have h : HasDerivAt (fun s : ℝ => x + s • d.U x) (d.U x) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (d.U x)).const_add x)
  have he := (d.smooth.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt 0 h
  have hk : (fun s : ℝ => d.U (x + s • d.U x)) = (fun _ => d.U x) :=
    funext (d.shift x)
  change HasDerivAt (fun s : ℝ => d.U (x + s • d.U x)) _ _ at he
  rw [hk] at he
  simpa using he.unique (hasDerivAt_const (0:ℝ) (d.U x))

end Drift

namespace Motion
variable (m : Motion) (b : Body) (c t : ℝ)
def Y (c t : ℝ) (x : Vec) := (dilation c t)⁻¹ • m.pos t x
def Z (c t : ℝ) (x : Vec) := dilation c t • m.vel t x - c • m.pos t x
def frameWork (f : Vec → Vec) (c t : ℝ) (x : Vec) := work (m.F t x) (spatial f (m.Y c t x))
def frameLoad (b : Body) (f : Vec → Vec) (c t : ℝ) (x : Vec) :=
  (m.compression b t x - m.ambient b c t x) * trace (spatial f (m.Y c t x))
def flux (f : Vec → Vec) (c t : ℝ) (x : Vec) :=
  pair (m.Z c t x) (fderiv ℝ f (m.Y c t x) (m.Z c t x)) / dilation c t ^ 2

def FrameMass (b : Body) (c t : ℝ) :=
  ∀ f : Vec → ℝ, ContDiff ℝ 1 f →
    HasDerivAt (fun s => ∫ x, f (m.Y c s x) ∂b.mass)
      (∫ x, fderiv ℝ f (m.Y c t x) (m.Z c t x) / dilation c t ^ 2 ∂b.mass) t

def FrameMomentum (b : Body) (c t : ℝ) :=
  ∀ f : Vec → Vec, ContDiff ℝ 1 f →
    Integrable (m.frameWork f c t) b.shear ∧ Integrable (m.frameLoad b f c t) b.vol ∧
    HasDerivAt (fun s => ∫ x, pair (m.Z c s x) (f (m.Y c s x)) ∂b.mass)
      ((∫ x, m.flux f c t x ∂b.mass) - (∫ x, m.frameWork f c t x ∂b.shear) +
        ∫ x, m.frameLoad b f c t x ∂b.vol) t

structure Flow (b : Body) (d : Drift) (c T : ℝ) : Prop extends m.Balance b c T 0 where
  start : ∀ x ∈ b.region, m.pos 0 x = x
  speed : ∀ x ∈ b.region, m.vel 0 x = d.launch c x
  joint : Continuous (fun p : ℝ × Vec => m.pos p.1 p.2)
  frameMass : ∀ t ∈ Icc 0 T, 0 < dilation c t → m.FrameMass b c t
  frameMomentum : ∀ t ∈ Icc 0 T, 0 < dilation c t → m.FrameMomentum b c t

end Motion
end Kasumi.FreeBoundary
end
#print axioms Kasumi.FreeBoundary.Drift.along
