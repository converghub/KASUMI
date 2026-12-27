import InteractionIntegrate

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
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ)

variable {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)
include ht hj

theorem time_finite {f : Kernel} (hf : SmoothKernel f) :
    IntervalIntegrable (spatial P T ξ f) volume t₀ t₁ := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht]
  exact (spatial_cont P T ξ hf).mono hj

theorem window_eq {f s : Kernel} (hf : SmoothKernel f) (hs : SmoothKernel s) :
    foldTrain P T ξ (onWindow P.D f s t₀ t₁) =
      spacetime P T ξ f t₀ t₁ + spatial P T ξ s t₀ - spatial P T ξ s t₁ := by
  rw [train_window P T ξ _ _ hf,spatial_eq P T ξ hs (hj (left_mem_Icc.mpr ht)),
    spatial_eq P T ξ hs (hj (right_mem_Icc.mpr ht))]
  unfold spacetime
  congr 2
  symm
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  exact fun _ he => spatial_eq P T ξ hf (hj he)

theorem spacetime_sub {f g : Kernel} (hf : SmoothKernel f) (hg : SmoothKernel g) :
    spacetime P T ξ (fun t X w x => f t X w x - g t X w x) t₀ t₁ =
    spacetime P T ξ f t₀ t₁ - spacetime P T ξ g t₀ t₁ := by
  unfold spacetime
  rw [←intervalIntegral.integral_sub (time_finite P T ξ ht hj hf) (time_finite P T ξ ht hj hg)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t h
  exact intervalIntegral.integral_sub (spatial_identity P T ξ hf (hj h)).finite
    (spatial_identity P T ξ hg (hj h)).finite

theorem spacetime_add {f g : Kernel} (hf : SmoothKernel f) (hg : SmoothKernel g) :
    spacetime P T ξ (fun t X w x => f t X w x + g t X w x) t₀ t₁ =
    spacetime P T ξ f t₀ t₁ + spacetime P T ξ g t₀ t₁ := by
  unfold spacetime
  rw [←intervalIntegral.integral_add (time_finite P T ξ ht hj hf) (time_finite P T ξ ht hj hg)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t h
  exact intervalIntegral.integral_add (spatial_identity P T ξ hf (hj h)).finite
    (spatial_identity P T ξ hg (hj h)).finite

theorem spacetime_eq {f g : Kernel}
    (he : ∀ t ∈ times a, ∀ X w x, f t X w x = g t X w x) :
    spacetime P T ξ f t₀ t₁ = spacetime P T ξ g t₀ t₁ := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t h
  apply intervalIntegral.integral_congr
  intro X _
  exact he t (hj h) X _ _

end Kasumi.Interaction
#print axioms Kasumi.Interaction.time_finite
#print axioms Kasumi.Interaction.window_eq
#print axioms Kasumi.Interaction.spacetime_sub
#print axioms Kasumi.Interaction.spacetime_add
#print axioms Kasumi.Interaction.spacetime_eq
