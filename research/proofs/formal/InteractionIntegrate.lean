import InteractionEulerian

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

variable (h : Admits a p) (c r t₀ t₁ : ℝ) {f : Kernel} (hf : SmoothKernel f) (s : Kernel)
include hf

theorem half_cont :
    Continuous fun t => foldHalf P h c r (block P.D f t) :=
  (((block_continuous P c r hf _ _ (rear_cont h P.α r)).add
    (block_continuous P c r hf _ _ (fore_cont h P.α r))).add
    (block_continuous P c r hf _ _ (mid_cont a p P.α r))).add
    (block_continuous P c r hf _ _ (far_cont r))

theorem cell_cont :
    Continuous fun t => foldPair P h c (block P.D f t) :=
  (half_cont P h c 1 hf).add (half_cont P h c (-1) hf)

theorem window_cont :
    Continuous fun t => foldTrain P T ξ (block P.D f t) :=
  continuous_finset_sum _ fun k _ => cell_cont P (ok T k) (site ξ k.val) hf

theorem spatial_cont :
    ContinuousOn (spatial P T ξ f) (times a) :=
  (window_cont P T ξ hf).continuousOn.congr (fun _ ht => spatial_eq P T ξ hf ht)

theorem half_window :
    foldHalf P h c r (onWindow P.D f s t₀ t₁) =
      (∫ t in t₀..t₁, foldHalf P h c r (block P.D f t)) +
      foldHalf P h c r (block P.D s t₀) - foldHalf P h c r (block P.D s t₁) := by
  have h₁ := (block_continuous P c r hf (BuriedWeak.fixed 0) (BuriedWeak.shock a p)
    (rear_cont h P.α r)).intervalIntegrable (μ:=volume) t₀ t₁
  have h₂ := (block_continuous P c r hf (BuriedWeak.shock a p) (contact a p)
    (fore_cont h P.α r)).intervalIntegrable (μ:=volume) t₀ t₁
  have h₃ := (block_continuous P c r hf (contact a p) movingEdge
    (mid_cont a p P.α r)).intervalIntegrable (μ:=volume) t₀ t₁
  have h₄ := (block_continuous P c r hf movingEdge (BuriedWeak.fixed 2)
    (far_cont r)).intervalIntegrable (μ:=volume) t₀ t₁
  simp only [foldHalf,onWindow]
  rw [intervalIntegral.integral_add ((h₁.add h₂).add h₃) h₄,
    intervalIntegral.integral_add (h₁.add h₂) h₃,intervalIntegral.integral_add h₁ h₂]
  ring

theorem cell_window :
    foldPair P h c (onWindow P.D f s t₀ t₁) =
      (∫ t in t₀..t₁, foldPair P h c (block P.D f t)) +
      foldPair P h c (block P.D s t₀) - foldPair P h c (block P.D s t₁) := by
  simp only [foldPair,half_window P h c _ t₀ t₁ hf]
  rw [intervalIntegral.integral_add ((half_cont P h c 1 hf).intervalIntegrable _ _)
    ((half_cont P h c (-1) hf).intervalIntegrable _ _)]
  ring

theorem train_window :
    foldTrain P T ξ (onWindow P.D f s t₀ t₁) =
      (∫ t in t₀..t₁, foldTrain P T ξ (block P.D f t)) +
      foldTrain P T ξ (block P.D s t₀) - foldTrain P T ξ (block P.D s t₁) := by
  simp only [foldTrain,cell_window P _ _ t₀ t₁ hf,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [intervalIntegral.integral_finset_sum
    (f:=fun k : Index T => fun t => foldPair P (ok T k) (site ξ k.val) (block P.D f t))
    (fun k _ => (cell_cont P (ok T k) _ hf).intervalIntegrable _ _)]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.half_cont
#print axioms Kasumi.Interaction.cell_cont
#print axioms Kasumi.Interaction.window_cont
#print axioms Kasumi.Interaction.spatial_cont
#print axioms Kasumi.Interaction.half_window
#print axioms Kasumi.Interaction.cell_window
#print axioms Kasumi.Interaction.train_window
