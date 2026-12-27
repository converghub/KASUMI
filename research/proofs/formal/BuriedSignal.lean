import BuriedMinimax

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

def shape (p : ℝ) := (p-1)/(p+3)
def probe (p : ℝ) := (p-1)*shape p^2
def slope (u : ℝ) := u^2*(3-2*u)
def secant (u v : ℝ) := u^2+u*v+v^2-u*v*(u+v)

variable {p q z : ℝ} (hp : 1 ≤ p) (hq : p ≤ q)

include hp
theorem shape_range : 0 ≤ shape p ∧ shape p < 1 :=
  ⟨div_nonneg (sub_nonneg.mpr hp) (by linarith), (div_lt_one (by linarith : 0 < p+3)).mpr
    (by linarith)⟩

theorem bounded_shape : (p+3)*shape p = p-1 := by
  exact mul_div_cancel₀ _ (show p+3 ≠ 0 by linarith)

theorem shape_residual : p-probe p = (1+2*shape p)^2 := by
  unfold probe
  linear_combination -(shape p+1)*bounded_shape hp

include hq
theorem ordered_shape : shape p ≤ shape q := by
  rw [shape,shape,div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem probe_difference : probe q - probe p = secant (shape p) (shape q)*(q-p) := by
  let u := shape p
  let v := shape q
  have hs : q-p = (q-p)*(u+v-u*v)+4*(v-u) := by
    unfold u v
    linear_combination (1-shape q)*bounded_shape hp - (1-shape p)*bounded_shape (hp.trans hq)
  rw [show probe q = q-(1+2*v)^2 by unfold v; linarith only [shape_residual (hp.trans hq)],
      show probe p = p-(1+2*u)^2 by unfold u; linarith only [shape_residual hp]]
  change q-(1+2*v)^2-(p-(1+2*u)^2) = secant u v*(q-p)
  unfold secant
  linear_combination (1+u+v)*hs

end Kasumi.Buried
#print axioms Kasumi.Buried.shape_range
#print axioms Kasumi.Buried.bounded_shape
#print axioms Kasumi.Buried.shape_residual
#print axioms Kasumi.Buried.ordered_shape
#print axioms Kasumi.Buried.probe_difference
