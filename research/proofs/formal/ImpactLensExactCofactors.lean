import ImpactLensExactMatrix

/-! Cofactors for the three shear-sensitive contrasts. The same formulas apply to exact rational sensor inputs and real analysis of their geometry. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface


variable {K : Type} [Field K]

/-- The three nonconstant masks see the three distributed heats. The last mask
    has no upper support. The two remaining heat channels are point sources. -/
structure Modes (K : Type) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K
  g : K
  h : K

def coeff (h a b : K) : Modes K :=
  let z := fun x : K => x^3+3*x*h^2/20
  let u := 1-h/2
  let v := 1+h/2
  ⟨(a+b-v)/2,z a,(z b-z v)/7,(u-a+2-b)/2,z u-z a,(8-z b)/7,u/2,z u⟩

def modes (d : Shape) := coeff d.h d.a d.b

variable (m : Modes K)

def determinant := m.b*m.f*m.g + m.c*m.d*m.h - m.a*m.f*m.h - m.c*m.e*m.g

def row (A B C : K) : Fin 5 → K := ![-(A+B+C),0,A,B,C]

def dragRow := row (-m.f*m.h) (m.c*m.h) (m.b*m.f-m.c*m.e)
def fluidRow := row (m.f*m.g) (-m.c*m.g) (m.c*m.d-m.a*m.f)
def solidRow := row (m.d*m.h-m.e*m.g) (m.b*m.g-m.a*m.h) (m.a*m.e-m.b*m.d)

def shockRow (p : K) : Fin 5 → K := ![p+1,-1,0,0,0]
def decodeRows (p : K) : Fin 5 → Fin 5 → K :=
  let u := fun j => dragRow m j / determinant m
  let v := fun j => fluidRow m j / determinant m
  let w := fun j => solidRow m j / determinant m
  ![shockRow p,u,v,w,fun j => -shockRow 0 j-u j-v j-w j]

def simulate (p : K) (x : Fin 5 → K) : Fin 5 → K :=
  let t := x 0+x 1+x 2+x 3+x 4
  ![t,t+p*(x 1+x 2+x 3+x 4),
    t+p*(m.a*x 1+m.b*x 2+m.c*x 3),t+p*(m.d*x 1+m.e*x 2+m.f*x 3),
    t+p*(m.g*x 1+m.h*x 2)]

def solution (p : K) (y : Fin 5 → K) (i : Fin 5) :=
  (∑ j, decodeRows m p i j*y j)/p

theorem geometric (d : Shape) (p : ℝ) (x : Channels) : response d p x = simulate (modes d) p x := by
  funext i
  fin_cases i <;> simp [response,weights,simulate,modes,coeff,cube,low,high,
    Fin.sum_univ_five,rawTotal]

theorem forward (d : Shape) {p : ℝ} (hp : 0 < p) (c : Rim.Arc) (x : Channels) :
    lensDesign c (layout d hp) x = simulate (modes d) p x :=
  (matrix_eq d hp c x).trans (geometric d p x)

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.geometric
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.forward
