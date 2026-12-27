import SimplexPiola

/-! The matrix formula for a divergence agrees with coordinate derivatives
of any differentiable physical field whose composition with the element
map is the local representation. Agreement is only needed in a neighborhood
of the evaluation point. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

open Filter
open scoped Topology

variable {F u U : Field I} {A : Tensor I} {Z : Scalar I} {x : Pt I}

def unitDir (i : I) : Pt I := fun j => if j = i then 1 else 0
def jacColumn (F : Field I) (i : I) (x : Pt I) (j : I) := jac F j i x

def Represents (F u U : Field I) (x : Pt I) :=
  (∀ j, DifferentiableAt ℝ (U j) (point F x)) ∧
  (∀ j, u j =ᶠ[𝓝 x] (U j) ∘ point F)

theorem unit_deriv (x : Pt I) (i : I) :
    HasDerivAt (axis x i) (unitDir i) (0 : ℝ) := by
  rw [hasDerivAt_pi]
  exact fun j => hasD_coord i j x

theorem point_deriv (hF : ∀ i, Poly 2 (F i)) (x : Pt I) (i : I) :
    HasDerivAt (fun t => point F (axis x i t)) (jacColumn F i x) (0 : ℝ) := by
  rw [hasDerivAt_pi]
  exact fun j => regular (hF j) i x

theorem coord_deriv {p : Scalar I} (hp : DifferentiableAt ℝ p x) (i : I) :
    D i p x = fderiv ℝ p x (unitDir i) := by
  have he : HasFDerivAt p (fderiv ℝ p x) (axis x i 0) := by
    rw [axis_zero]; exact hp.hasFDerivAt
  exact (he.comp_hasDerivAt _ (unit_deriv x i)).deriv

theorem jac_deriv (hF : ∀ i, Poly 2 (F i)) (h : Represents F u U x) (i j : I) :
    D i (u j) x = fderiv ℝ (U j) (point F x) (jacColumn F i x) := by
  have he : HasFDerivAt (U j) (fderiv ℝ (U j) (point F x)) (point F (axis x i 0)) := by
    rw [axis_zero]; exact (h.1 j).hasFDerivAt
  have hc : Tendsto (axis x i) (𝓝 (0 : ℝ)) (𝓝 x) := by
    have h₁ := (unit_deriv x i).continuousAt
    simpa only [ContinuousAt,axis_zero] using h₁
  have hd := he.comp_hasDerivAt _ (point_deriv hF x i)
  have hh := (h.2 j).comp_tendsto hc
  exact (hd.congr_of_eventuallyEq hh).deriv

theorem contract_jac (g : Geometry F A Z) (x : Pt I) (j : I) :
    ∑ i, A i j x • jacColumn F i x = Z x • unitDir j := by
  funext a
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul,jacColumn,unitDir]
  simp only [mul_comm (A _ _ _),g.right]
  split <;> simp

theorem chain_column (g : Geometry F A Z) (h : Represents F u U x) (j : I) :
    ∑ i, A i j x * D i (u j) x = Z x * D j (U j) (point F x) := by
  have he := congrArg (fderiv ℝ (U j) (point F x)) (contract_jac g x j)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  simp only [jac_deriv g.shape h,coord_deriv (h.1 j)]
  exact he

theorem chain_rule (g : Geometry F A Z) (h : Represents F u U x) :
    weighted A u x = Z x * divergence U (point F x) := by
  rw [weighted,sum_comm]
  simp only [chain_column g h,divergence,mul_sum]

theorem physical_div (g : Geometry F A Z) (hz : Z x ≠ 0) (h : Represents F u U x) :
    geomDiv A Z u x = divergence U (point F x) := by
  rw [geomDiv,chain_rule g h]
  field_simp

end Kasumi.Simplex

#print axioms Kasumi.Simplex.unit_deriv
#print axioms Kasumi.Simplex.point_deriv
#print axioms Kasumi.Simplex.coord_deriv
#print axioms Kasumi.Simplex.jac_deriv
#print axioms Kasumi.Simplex.contract_jac
#print axioms Kasumi.Simplex.chain_column
#print axioms Kasumi.Simplex.chain_rule
#print axioms Kasumi.Simplex.physical_div
