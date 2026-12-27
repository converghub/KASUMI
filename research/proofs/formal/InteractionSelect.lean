import InteractionCell
import BuriedWeakSelect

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

open MeasureTheory
variable (ξ D t : ℝ)

def assemble : (n : ℕ) → (Fin n → ℝ → Sample) → ℝ → Sample
  | 0, _, _ => ⟨outerLayer (-1),(-1)*2⟩
  | n+1, build, X =>
    if X ≤ boundary ξ D t n then assemble n (fun k => build k.castSucc) X
    else build (Fin.last n) X

theorem assemble_global {n : ℕ} (F : Fin n → ℝ → Sample) (X : ℝ)
    (hf : ∀ k, ContinuousLayer (F k X).field) : ContinuousLayer (assemble ξ D t n F X).field := by
  induction n with
  | zero => exact far_cont (-1)
  | succ n ih =>
    rw [assemble]
    split
    · exact ih _ fun k => hf k.castSucc
    exact hf (Fin.last n)

theorem assemble_integral (f : Kernel) {n : ℕ} (F : Fin n → ℝ → Sample) (G : Fin n → ℝ)
    (hg : ∀ k, IntegralAt (fun X => evaluate f t X (F k X))
      (boundary ξ D t k.val) (boundary ξ D t (k.val+1)) (G k)) :
    IntegralAt (fun X => evaluate f t X (assemble ξ D t n F X))
    (ξ+D*t) (boundary ξ D t n) (∑ k, G k) := by
  induction n with
  | zero =>
    rw [first_boundary]
    exact ⟨IntervalIntegrable.refl, by simp⟩
  | succ n ih =>
    have h₁ : ξ+D*t ≤ boundary ξ D t n := by
      unfold boundary
      have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
      linarith
    have h₂ : boundary ξ D t n ≤ boundary ξ D t (n+1) := by
      rw [next_boundary]
      linarith
    have hl := ih (fun k => F k.castSucc) (fun k => G k.castSucc) (fun k => hg k.castSucc)
    rw [Fin.sum_univ_castSucc G]
    exact bridge (evaluate f t) h₁ h₂ hl (hg (Fin.last n))

end Kasumi.Interaction
#print axioms Kasumi.Interaction.assemble_global
#print axioms Kasumi.Interaction.assemble_integral
