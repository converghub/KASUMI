import InteractionSystem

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

variable (i : I) (m : Kind) (φ : Test4) (B : Rect)

theorem exchange_zero (m : Kind) (hm : conservative m) (G : I → EOS)
    (q : I → State V) (d : ℝ) : (∑ i, rhs G q d i m) = 0 := by
  have hk := (auto_law q).1
  cases m with
  | mass => simp [rhs]
  | momentum k =>
    simp only [rhs,PhaseDrag.force,Finset.sum_neg_distrib,
      PhaseDrag.balanced_force hk,neg_zero]
  | energy =>
    simp only [rhs,Finset.sum_sub_distrib,PhaseDrag.balanced_force Buried.exchange_law.1,
      sub_zero,PhaseDrag.work (EulerRay.vel q) hk]
    exact sub_self _
  | _ => exact False.elim hm

theorem spacetime_sum {α : Type*} (l : Finset α) (F : α → Kernel)
    (hf : ∀ i, SmoothKernel (F i)) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hj : Icc t₀ t₁ ⊆ times a) :
    (∑ i ∈ l, spacetime P T ξ (F i) t₀ t₁) =
      spacetime P T ξ (fun t X w x => ∑ i ∈ l, F i t X w x) t₀ t₁ := by
  unfold spacetime
  rw [←intervalIntegral.integral_finset_sum (f:=fun i => spatial P T ξ (F i))
    (fun i _ => time_finite P T ξ ht hj (hf i))]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t h
  exact (intervalIntegral.integral_finset_sum (f:=fun i => kernelAt P T ξ (F i) t)
    (fun i _ => (spatial_identity P T ξ (hf i) (hj h)).finite)).symm


variable {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)
include ht hj

theorem exchanges_cancel (hm : conservative m) :
    (∑ i, fromBulk P T ξ i m φ B t₀ t₁) = 0 := by
  rw [show (∑ i, fromBulk P T ξ i m φ B t₀ t₁) =
      spacetime P T ξ (fun t X w x => ∑ i, forcing P i m φ B t X w x) t₀ t₁ from
      spacetime_sum P T ξ Finset.univ (fun i => forcing P i m φ B)
        (fun i => forcing_regular P i m φ B) ht hj]
  apply integral_zero_on ht
  intro t _
  apply integral_zero_on (width_nonnegative P T ξ t)
  intro X _
  let s := sample P T ξ t X
  have h (i : I) : Continuous (forcing4 P i m φ t X s.field s.localX) :=
    forcing_cont P i m φ (sample_global P T ξ t X) continuous_const
      continuous_const continuous_const continuous_id
  change (∑ i, BuriedWeak.across B (forcing4 P i m φ t X s.field s.localX)) = 0
  rw [←across_sum B Finset.univ
    (f:=fun i => forcing4 P i m φ t X s.field s.localX) (fun i _ => h i)]
  apply across_zero_on
  intro u _
  simp only [forcing4,←Finset.sum_mul,exchange_zero m hm,zero_mul]

theorem mixture_conservative (hm : conservative m) :
    (∑ i, transported4 P T ξ i m φ B t₀ t₁) + (∑ i, stock P T ξ i m φ B t₀) =
    (∑ i, stock P T ξ i m φ B t₁) + (∑ i, throughEnds P i m φ B T ξ t₀ t₁) +
    (∑ i, sides P T ξ i m φ B t₀ t₁) := by
  have he := Finset.sum_congr (s₂:=Finset.univ) rfl
    (fun i _ => weak_conservation P T ξ i m φ B ht hj hm)
  simp only [separate_sources P T ξ _ m φ B ht hj,Finset.sum_add_distrib,
    exchanges_cancel P T ξ m φ B ht hj hm,add_zero] at he
  exact he

end Kasumi.Interaction
#print axioms Kasumi.Interaction.exchange_zero
#print axioms Kasumi.Interaction.spacetime_sum
#print axioms Kasumi.Interaction.exchanges_cancel
#print axioms Kasumi.Interaction.mixture_conservative
