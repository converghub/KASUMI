import ImpactCylinderRimResponse
import ImpactCylinderRimShapes

/-! Five co-moving cells at one time horizon. The first is rectangular.
The other widths vary as even powers of height on the shear layers.
Every reading has the same units and the same shock contribution. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

abbrev Channels := Fin 5 → ℝ

def physicalChannels (m : Balance.Ledger) : Channels :=
  ![m.front,m.drag,m.fluid,m.solid,m.slip]

def rawTotal (x : Channels) := x 0 + x 1 + x 2 + x 3 + x 4

def forwardHeat (p : ℝ) (x : Channels) : Channels :=
  let t := rawTotal x
  ![t,t+p*(x 1+x 2+x 3+x 4),t+p*(4/3*x 1+3/5*x 2+93/35*x 3+x 4),
    t+p*(16/5*x 1+3/7*x 2+381/49*x 3+x 4),
    t+p*(64/7*x 1+1/3*x 2+73/3*x 3+x 4)]

def apertures (p : ℝ) (hp : 0 < p) : Fin 5 → Lens :=
  ![rectangular,polynomialLens 0 p hp,polynomialLens 1 p hp,
    polynomialLens 2 p hp,polynomialLens 3 p hp]

def capture (p : ℝ) (hp : 0 < p) (r : Rig) (f : Profile) (c : Arc) (v : Vec)
    (T a b : ℝ) : Channels :=
  fun i => thermalRead (apertures p hp i) r f c v T a b

variable {p : ℝ} (hp : 0 < p)

theorem polynomial_read (m : Balance.Ledger) (n : ℕ) :
    matrixRead (polynomialLens n p hp) c m =
      m.front + (2+p*(2^(2*n+1)/(2*n+1 : ℝ)))/2*m.drag +
      3*(1/3+p*(1/(2*n+3 : ℝ)))*m.fluid +
      3/7*(7/3+p*((2^(2*n+3)-1)/(2*n+3 : ℝ)))*m.solid + (1+p)*m.slip := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := shape_moments n hp c
  rw [matrixRead,h₀,h₁,h₂,h₃]

theorem forward_exact (m : Balance.Ledger) :
    (fun k => matrixRead (apertures p hp k) c m) = forwardHeat p (physicalChannels m) := by
  obtain ⟨h₀,h₁,h₂⟩ := rectangle_moments c
  have hr : matrixRead rectangular c m = Control.total m := by
    rw [matrixRead,h₀,h₁,h₂]
    simp only [rectangular,Control.total]
    ring
  funext k
  fin_cases k <;>
    simp [apertures,hr,Control.total,polynomial_read,forwardHeat,rawTotal,physicalChannels] <;> ring

variable {r c} {T a b : ℝ}

theorem measured_heats (hD : r.D = 0) (hb : Band c a b)
    (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) :
    capture p hp r f c v T a b = forwardHeat p (physicalChannels (report r f c v T a b)) := by
  rw [← forward_exact c hp]
  exact funext fun _ => shape_response f v _ hD hb hT ht

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.polynomial_read
#print axioms Kasumi.Impact.Atlas.Cylinder.forward_exact
#print axioms Kasumi.Impact.Atlas.Cylinder.measured_heats
