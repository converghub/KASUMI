import validation

/-! Shared coupled grid model for the three-dimensional CAE calculation. -/
noncomputable section

/-! Mechanical and thermal coordinates used by KASUMI CAE.
A velocity degree of freedom may belong to either side of a cut.
Each row represents one linear measurement on the velocity or displacement.
Its restoring and damping forces act by the *same transpose*. Volumes,
lengths, and surface areas are included in the coefficients. -/
namespace Kasumi.Grid

abbrev Field (I : Type) := I → ℝ
abbrev State (I : Type) := Field I × Field I

structure Mesh (I R : Type) where
  mass : I → ℝ
  coeff : R → I → ℝ
  spring : R → ℝ
  drag : R → ℝ
  /-- Interphase drag, fluid viscosity, solid viscosity and interfacial slip. -/
  channel : R → Fin 4
  positive : ∀ i, 0 < mass i
  elastic : ∀ r, 0 ≤ spring r
  dissipative : ∀ r, 0 ≤ drag r

variable {I R : Type} [Fintype I] [Fintype R]

def midpoint (u v : Field I) : Field I := fun i => (u i + v i)/2

def Kinematic (h : ℝ) (x y : State I) :=
  ∀ i, y.1 i - x.1 i = h * midpoint x.2 y.2 i

def pairing (f v : Field I) := ∑ i, f i * v i

namespace Mesh
variable (g : Mesh I R)

def row (u : Field I) : Field R := fun r => ∑ i, g.coeff r i * u i

def adj (s : Field R) : Field I := fun i => ∑ r, g.coeff r i * s r

def load (d v : Field I) : Field I :=
  g.adj fun r => g.spring r * g.row d r + g.drag r * g.row v r

def square (x : State I) :=
  (∑ i, g.mass i * (x.2 i)^2) + ∑ r, g.spring r * (g.row x.1 r)^2

def energyNorm (x : State I) := Real.sqrt (g.square x)
def dual (f : Field I) := Real.sqrt (∑ i, (f i)^2 / g.mass i)

def power (v : Field I) := ∑ r, g.drag r * (g.row v r)^2
def heat (k : Fin 4) (v : Field I) :=
  ∑ r, if g.channel r = k then g.drag r * (g.row v r)^2 else 0

/-- Force residual integrated over one step. A separate kinematic check
fixes the displacement by the stored midpoint velocities. -/
def residual (h : ℝ) (f : Field I) (x y : State I) : Field I :=
  fun i => g.mass i * (y.2 i - x.2 i) +
    h * (g.load (midpoint x.1 y.1) (midpoint x.2 y.2) i - f i)

def Step (h : ℝ) (f : Field I) (x y : State I) :=
  Kinematic h x y ∧ g.residual h f x y = 0

def rate (f : Field I) (x : State I) : State I :=
  (x.2,fun i => (f i - g.load x.1 x.2 i)/g.mass i)

theorem adjoint (s : Field R) (u : Field I) :
    pairing (g.adj s) u = ∑ r, s r * g.row u r := by
  unfold pairing adj row
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring

theorem power_split (u : Field I) :
    ∑ k, g.heat k u = g.power u := by
  unfold heat power
  rw [Finset.sum_comm]
  simp

theorem heat_nonneg (k : Fin 4) (u : Field I) : 0 ≤ g.heat k u :=
  Finset.sum_nonneg fun _ _ => by
    split
    · exact mul_nonneg (g.dissipative _) (sq_nonneg _)
    exact le_rfl

theorem power_nonneg (u : Field I) : 0 ≤ g.power u :=
  Finset.sum_nonneg fun r _ => mul_nonneg (g.dissipative r) (sq_nonneg _)

theorem square_nonneg (x : State I) : 0 ≤ g.square x := by
  exact add_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (g.positive i).le (sq_nonneg _))
    (Finset.sum_nonneg fun r _ => mul_nonneg (g.elastic r) (sq_nonneg _))

theorem square_eq (x : State I) : (g.energyNorm x)^2 = g.square x :=
  Real.sq_sqrt (g.square_nonneg x)

omit [Fintype R] in
theorem dual_sq (f : Field I) : (g.dual f)^2 = ∑ i, (f i)^2 / g.mass i :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (g.positive i).le)

end Mesh
end Kasumi.Grid

end

#print axioms Kasumi.Grid.Mesh.adjoint
#print axioms Kasumi.Grid.Mesh.power_split
#print axioms Kasumi.Grid.Mesh.heat_nonneg
#print axioms Kasumi.Grid.Mesh.power_nonneg
#print axioms Kasumi.Grid.Mesh.square_nonneg
#print axioms Kasumi.Grid.Mesh.square_eq
#print axioms Kasumi.Grid.Mesh.dual_sq
