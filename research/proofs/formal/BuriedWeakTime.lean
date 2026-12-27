import BuriedWeakIntegrate

noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

open MeasureTheory
variable (P : Setup) (T : Train a) (ξ : ℝ)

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

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.time_finite
#print axioms Kasumi.BuriedWeak.window_eq
#print axioms Kasumi.BuriedWeak.spacetime_sub
#print axioms Kasumi.BuriedWeak.spacetime_add
#print axioms Kasumi.BuriedWeak.spacetime_eq
