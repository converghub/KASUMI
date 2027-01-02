import medium_acc_system

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

def Layer (K : ℝ) (R V : ℝ → ℝ) (x : ℝ) : Prop :=
  0 < x ∧ 0 < R x ∧ ∃ r v : ℝ, HasDerivAt R r x ∧ HasDerivAt V v x ∧
    (V x-2*x)*r + R x*v = -2*R x - R x*V x/x ∧ (V x-2*x)*v + K*r = -V x

def tube (K : ℝ) (R V : ℝ → ℝ) (F : Wave.Profile) : Wave.Field :=
  fun t r θ _ =>
    let x := r/t^2
    Driven.gasState t (R x) (V x) K (F (t^6*x*R x*(V x-2*x),θ))

def face (b t : ℝ) := b*t^2
def radius (b t y : ℝ) := Real.sqrt ((face b t)^2 + 2*y)
def rate (b t : ℝ) := 2*b^2*t^3
def slope (b t : ℝ) := 6*b^2*t^2
def offset (b t : ℝ) := (face b t)^2-b^2
def radial (b t r : ℝ) := rate b t/r
def accel (b t r : ℝ) := slope b t/r - (rate b t)^2/r^3
def strain (b t y : ℝ) := (radius b t y)^2 / (b^2+2*y)
def stored (b t G y : ℝ) := G/2*(strain b t y + 1/strain b t y-2)
def stretch (b t G r : ℝ) := G*(r^2/(r^2-offset b t)-(r^2-offset b t)/r^2)
def liquidGap (b t μ r : ℝ) := 4*μ*rate b t/r^2
def solidGap (b t G η r : ℝ) := stretch b t G r + liquidGap b t η r
def primitive (b t ρ α μ r : ℝ) :=
  (ρ*slope b t+α*rate b t)*Real.log r +
  (ρ*(rate b t)^2-4*μ*rate b t)/2 * (1/r^2)
def potential (b t G r : ℝ) :=
  G/2*(Real.log (r^2-offset b t)-2*Real.log r-offset b t/r^2)
def liquidT (b t P ρl α μ r : ℝ) :=
  -P*t^4 + (primitive b t ρl α μ r - primitive b t ρl α μ (face b t))
def solidT (b t P L ρl ρs α μ G η r : ℝ) :=
  let u := radius b t L
  liquidT b t P ρl α μ u + (primitive b t ρs 0 η r - primitive b t ρs 0 η u)
    + (potential b t G r - potential b t G u)
def drag (b t α r : ℝ) := α*(radial b t r)^2
def visc (b t μ r : ℝ) := 4*μ*(rate b t/r^2)^2

theorem face_pos {b t : ℝ} (hb : 0 < b) (ht : 0 < t) : 0 < face b t := by
  unfold face
  positivity

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.face_pos
