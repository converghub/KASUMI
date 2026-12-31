import ImpactBlockingTransfer
import ImpactEnvelopeJoint

/-! Pressure and temperature can be measured perfectly without resolving the
constitutive split. The remaining minimax uncertainty adds exactly to the
three-error budget for the independent uncertainty sets specified below. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {l j : ι} {w : Weights (Cut ι)} {D R S a b α β γ base B : ℝ}

open Film

def JointRisk (t p q : ℝ) (A : ι → Reading) (l j : ι)
    (D R S a b α β γ base : ℝ) (g : Quote → ℝ) (B : ℝ) :=
  ∀ F, screened t (target A l j) p q F → Reads A F →
    ∀ x y z, CoupledErrors D R S x y z →
      |base+a*stored A l j F+b*dissipation A l j F+α*x+β*y+γ*z-g (observe F (target A l j))| ≤ B

theorem joint_equiv (hr : 0 ≤ R) (hs : 0 ≤ S) (g : Quote → ℝ) :
    JointRisk t p q A l j D R S a b α β γ base g B ↔
    AffineRisk t (A j).τ (A l).s p q A (a-b)
      (base-a*(A l).U+b*(A j).U+α*D) g (B-Film.margin R S α β γ) := by
  have he (F : Plane → ℝ) (hf : Reads A F) :
      base+a*stored A l j F+b*dissipation A l j F+α*D =
        (a-b)*F (target A l j)+(base-a*(A l).U+b*(A j).U+α*D) := by
    rw [stored,dissipation,(hf j).1,(hf l).1]
    ring
  simp only [JointRisk,signed_spread D R S α β γ _ _ B hr hs,← le_sub_iff_add_le]
  constructor
  · intro h F hF hf
    have hh := h F hF hf
    rw [he F hf] at hh
    exact hh
  intro h F hF hf
  rw [he F hf]
  exact h F hF hf

theorem joint_estimator (ht : 0 < t) (hn : target A l j ∉ range (site ∘ A))
    (h : Stationary (width t (A j).τ (A l).s p q A) u r w)
    (hr : 0 ≤ R) (hs : 0 ≤ S) (D a b α β γ base : ℝ) :
    let g := predictor t (A j).τ (A l).s p q A w
    JointRisk t p q A l j D R S a b α β γ base
      (predict (transform (a-b) (base-a*(A l).U+b*(A j).U+α*D) g))
      (|a-b| * (u/2) + Film.margin R S α β γ) := by
  dsimp only
  rw [joint_equiv hr hs,add_sub_cancel_right]
  exact transfer _ _ (affine_upper ht h hn)

theorem joint_minimax [Finite ι] [Nonempty ι] (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : FitsTable t A) (hn : target A l j ∉ range (site ∘ A))
    (h : Stationary (width t (A j).τ (A l).s p q A) u r w) (hu : 0 < u)
    (hr : 0 ≤ R) (hs : 0 ≤ S) (D a b α β γ base B : ℝ) :
    (∃ g, JointRisk t p q A l j D R S a b α β γ base g B) ↔
      |a-b| * (u/2) + Film.margin R S α β γ ≤ B := by
  simp only [joint_equiv hr hs,affine_minimax ht hp hq ha hn h hu,le_sub_iff_add_le]

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.joint_equiv
#print axioms Kasumi.Impact.Envelope.Blocking.joint_estimator
#print axioms Kasumi.Impact.Envelope.Blocking.joint_minimax
