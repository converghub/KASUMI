import grid_history

/-! Normalized step polynomials, affine forcing and exact heat moments. -/
noncomputable section

namespace Kasumi.Grid.Mesh.Polynomial
open Set
variable {I R : Type} [Fintype I] [Fintype R]

/-- Sample a polynomial in the normalized step parameter. Both indices
0 and m are included. Only its values on [0,h] enter the estimate. -/
def curve {E : Type} [AddCommMonoid E] [Module ℝ E] (h : ℝ) (m : ℕ)
    (c : ℕ → E) (t : ℝ) : E :=
  ∑ j ∈ Finset.range (m+1), (t / h)^j • c j

/-- Force coefficients. The input is the two endpoint loads themselves. -/
def force (f u : Field I) : ℕ → Field I
  | 0 => f
  | 1 => u - f
  | _ + 2 => 0

def affine (h : ℝ) (f u : Field I) (t : ℝ) : Field I :=
  f + (t/h) • (u - f)

/-- Each coefficient of the integrated residual. For a degree m polynomial
we require c (m+1) = 0. -/
def defect (g : Mesh I R) (h : ℝ) (c : ℕ → State I) (f u : Field I) (j : ℕ) : State I :=
  ((j : ℝ) + 1) • c (j+1) - h • g.rate (force f u j) (c j)

def perturbation (g : Mesh I R) (h : ℝ) (m : ℕ) (c : ℕ → State I)
    (f u : Field I) (t : ℝ) : State I :=
  h⁻¹ • curve h m (defect g h c f u) t

def cost (g : Mesh I R) (h : ℝ) (m : ℕ) (c : ℕ → State I) (f u : Field I) : ℝ :=
  ∑ j ∈ Finset.range (m+1), g.energyNorm (defect g h c f u j) / ((j : ℝ)+1)

/-- Cross terms are needed because viscous work is quadratic. -/
def cross (g : Mesh I R) (k : Fin 4) (v w : Field I) :=
  ∑ r, if g.channel r = k then g.drag r * g.row v r * g.row w r else 0

def gram (g : Mesh I R) (h : ℝ) (m : ℕ) (c : ℕ → State I) (k : Fin 4) :=
  ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1),
    h * cross g k (c i).2 (c j).2 / ((i : ℝ) + (j : ℝ) + 1)

theorem origin {E : Type} [AddCommMonoid E] [Module ℝ E] (p : ℕ → E) :
    curve h m p 0 = p 0 := by
  simp [curve, Finset.sum_range_succ']

end Kasumi.Grid.Mesh.Polynomial

end

#print axioms Kasumi.Grid.Mesh.Polynomial.origin
