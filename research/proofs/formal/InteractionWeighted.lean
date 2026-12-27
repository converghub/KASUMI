import InteractionUnit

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


variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ) (i : I)
    {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)

include h hj

theorem cancel_lateral :
    transported4 P T ξ i .internal dilation panel t₀ t₁ =
      sides P T ξ i .internal dilation panel t₀ t₁ := by
  rw [transport_formula]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h]
  intro t ht
  apply intervalIntegral.integral_congr
  intro X _
  dsimp only [kernelAt,evaluate]
  rw [transported_internal P T ξ i t X 0,side_internal P i t X _ 0 _ (hj ht).1]
  rfl

theorem panel_budget :
    stock P T ξ i .internal dilation panel t₁ - stock P T ξ i .internal dilation panel t₀ =
      (bulkWork P T ξ i dilation panel t₀ t₁ +
        singular P dilation panel T ξ t₀ t₁ (reversible P.L i)) +
      singular P dilation panel T ξ t₀ t₁ (irreversible i) +
      bulkDrag P T ξ i dilation panel t₀ t₁ := by
  have he := weak_first_law P T ξ i dilation panel h hj
  rw [cancel_lateral P T ξ i h hj,ends_internal,add_zero] at he
  linear_combination -he

omit h hj

theorem sheet_density (p y : ℝ) (hy : 0 ≤ y) :
    irreversible i p y * Fan.span y = j i*rate p/2 := by
  rw [irreversible]
  linear_combination j i*rate p/2*span_reciprocal hy

theorem panel_track (a : Range) (p c r : ℝ) (ht : 0 ≤ t) :
    track P dilation panel 0 t (irreversible i) a p c r = t*(j i*rate p/2) := by
  have he : EqOn (fun y => irreversible i p y * Fan.span y) (fun _ => j i*rate p/2)
      (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    intro y hy
    exact sheet_density i p y hy.1
  simp only [track,dilation,panel_constant,intervalIntegral.integral_congr he,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero]

theorem shock_identity (z : ℝ) (ht : 0 ≤ t) :
    (∑ i, singular P dilation panel T ξ 0 t (irreversible i)) =
      readShock P.D P.B z P.α P.L P.hL T t := by
  rw [readShock,unpack]
  unfold singular
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [shock_total _ _ _ _ _ _ _ ht]
  simp only [pairTrack,panel_track _ _ _ _ _ _ ht,Fin.sum_univ_three]
  simp [j]
  ring

theorem drag_identity (z : ℝ) (ht : t ∈ times a) :
    (∑ i, bulkDrag P T ξ i dilation panel 0 t) =
      readDrag P.D P.B z P.α T t := by
  have hj : Icc 0 t ⊆ times a := fun _ hm => ⟨hm.1,hm.2.trans ht.2⟩
  rw [←integrated_friction P T ξ z ht]
  unfold bulkDrag
  rw [spacetime_sum P T ξ Finset.univ (fun i => dragKernel P i dilation panel)
    (fun i => drag_regular P i dilation panel) ht.1 hj]
  apply intervalIntegral.integral_congr
  intro u _
  apply intervalIntegral.integral_congr
  intro X _
  simp only [kernelAt,evaluate,dragKernel,panel_weight,drag_density P _ z,←Finset.sum_mul,
    stateAt,frictionGauge,EulerRay.friction,mul_comm,Finset.mul_sum]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.cancel_lateral
#print axioms Kasumi.Interaction.panel_budget
#print axioms Kasumi.Interaction.sheet_density
#print axioms Kasumi.Interaction.panel_track
#print axioms Kasumi.Interaction.shock_identity
#print axioms Kasumi.Interaction.drag_identity
