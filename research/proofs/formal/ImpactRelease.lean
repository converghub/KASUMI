import ImpactLedger
import ImpactDuration
import ImpactStorage

/-! A reflected liquid release. The liquid uses a degenerate viscosity
law, zero at strictly positive dilation and νρ on plateaux. Drag remains
active throughout. The heat flux is transverse to the expansion. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge

variable (d : Setup) (a : Fluid) (u x t : ℝ) (b i : Bool)

def branch : Body :=
  { Fan.body a u 0 x t with
    θ := fun z => (Fan.body a u 0 x t).θ z * factor b z
    v := fun z => axial (Fan.v a u (Fan.xi x t z)) (lateral d b i z)
    F := fun z j l => (Fan.body a u 0 x t).F z j l + (z 0 - d.start) * shearEntry d j l
    q := fun z => ![0,Fan.rho a u (Fan.xi x t z) * (drift d (z 0)^2 * y b z),0] }

def system : Mixture Bool where
  phase := branch d a u x t b
  resistance := fun z i j => if i = j then 0 else Fan.rho a u (Fan.xi x t z) / 2
  exchange := fun _ _ _ => 0

def viscosityLaw (d : Setup) (B : Body) (z : X) :=
  if 0 < trace (grad B z) then 0 else d.ν * B.ρ z

def left := path x t (Fan.head a u)
def right (q : ℝ) := path x t (Fan.tail a u q)

def tail (q : ℝ) (hq : -a.P < q) := wet d (Fan.terminal a q hq) (Fan.uStar a u q) b i

theorem pressure (z : X) (j l : Axis) :
    stress (branch d a u x t b i) z j l =
      if j = l then -(Fan.P a u (Fan.xi x t z) - a.g.pInf) else 0 := by
  simp [stress,branch,Fan.body,elastic]

theorem viscous (z : X) : viscosity (branch d a u x t b i) z = 0 := by
  simp [viscosity,diss,branch,Fan.body]

theorem plateaux (z : X) :
    (wet d a u b i).μ z = viscosityLaw d (wet d a u b i) z := by
  have h : trace (grad (wet d a u b i) z) = 0 := by
    simp +decide [trace,wet_grad,Fin.sum_univ_three,shearEntry]
  rw [viscosityLaw,h,if_neg (lt_irrefl _)]
  rfl

theorem widening {q e : ℝ} (hq : -a.P < q) (hn : q < 0) :
    Ordered t e (left a u x t) (right a u x t q) :=
  paths_ordered (Fan.ordered a u hq hn).1.le le_rfl

theorem sound {q e : ℝ} (hq : -a.P < q) {z : X}
    (hz : z ∈ region t e (left a u x t) (right a u x t q)) (ht : t < z 0) :
    0 < Fan.C a u (Fan.xi x t z) := by
  apply Fan.C_pos a u hq
  rw [Fan.xi,div_le_iff₀ (sub_pos.mpr ht)]
  have h := hz.2.1.2
  rw [right,path_pos] at h
  linarith only [h]

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.pressure
#print axioms Kasumi.Impact.Film.Release.viscous
#print axioms Kasumi.Impact.Film.Release.plateaux
#print axioms Kasumi.Impact.Film.Release.widening
#print axioms Kasumi.Impact.Film.Release.sound
