import InteractionLateral
import InteractionSource

/-! The z-boundary contribution uses the actual two end values of the flux.
    The volume term retains the derivative of this nonconstant flux. -/
noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

variable (B : Rect) (φ : Test4) (t X : ℝ)

def zBoundary (Z : ℝ → ℝ) :=
  ∫ y in B.y₀..B.y₁,
    Z B.z₁*φ.val ((t,X),(y,B.z₁))-Z B.z₀*φ.val ((t,X),(y,B.z₀))

theorem product_rule {Z dZ : ℝ → ℝ} (hz : Continuous Z) (hd : Continuous dZ)
    (h : ∀ z, HasDerivAt Z (dZ z) z) :
    BuriedWeak.across B (fun u => dZ u.2 * φ.val ((t,X),u) +
      Z u.2 * partialAt φ ez ((t,X),u)) = zBoundary B φ t X Z := by
  apply intervalIntegral.integral_congr
  intro y _
  let path := fun z : ℝ => ((t,X),(y,z))
  have hc : Continuous path := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hf := (hd.mul ((test_cont φ).comp hc)).add (hz.mul ((derivative_cont φ ez).comp hc))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => (h z).mul (z_derivative φ t X y z)) (hf.intervalIntegrable _ _)

theorem transverse_balance {f : Cross → ℝ} {Y Z dZ : ℝ → ℝ}
    (hf : Continuous f) (hy : Continuous Y) (hz : Continuous Z) (hd : Continuous dZ)
    (h : ∀ z, HasDerivAt Z (dZ z) z) :
    BuriedWeak.across B (fun u => f u + Y u.2*partialAt φ ey ((t,X),u) +
      (dZ u.2 * φ.val ((t,X),u) + Z u.2*partialAt φ ez ((t,X),u))) =
      BuriedWeak.across B f + (yJump B φ t X Y + zBoundary B φ t X Z) := by
  have hp : Continuous (fun u : Cross => ((t,X),u)) := continuous_const.prodMk continuous_id
  have hc := (hy.comp continuous_snd).mul ((derivative_cont φ ey).comp hp)
  have he := ((hd.comp continuous_snd).mul ((test_cont φ).comp hp)).add
    ((hz.comp continuous_snd).mul ((derivative_cont φ ez).comp hp))
  simp only [Function.comp_apply] at hc he
  rw [across_add B (hf.add hc) he,across_add B hf hc,tangential B φ t X Y hy,
    product_rule B φ t X hz hd h,add_assoc]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.product_rule
#print axioms Kasumi.Interaction.transverse_balance
