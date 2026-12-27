import InteractionHullRisk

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
variable {Ω : Type*} [MeasurableSpace Ω]
variable (W : Aperture a Ω) (s : Instant a) (P : FlowData) (ξ z : ℝ) (Φ : Advance)
variable {H : List ℝ} {N : ℕ} {ε η K : ℝ} {v : Channels} (T : Buried.Train a)
    (hs : Schedule a 0 H) (ha : P.α≠0) (hp : Fan.positive (resultT a P.α Φ H))
    (hn : T.points.length=N) (he : 0 ≤ ε) (hh : 0 ≤ η)
    (hv : canRead W s P T ξ ε η v)
open BuriedFV (Components Within closeSum)
variable (hfit : consistent W s N ε η v)

theorem image_consistent (hi : inImage W s N ε η v) : consistent W s N ε η v := by
  obtain ⟨hc,T,hT,ht⟩ := hi
  have he : gap₁ (view W s N ε η v).center (expected T s) ≤ (view W s N ε η v).remaining := by
    rw [ht]
    simpa only [gap₁,sub_self,abs_zero,add_zero] using hc
  exact ⟨expected T s,(train_image s N).mpr ⟨T,hT,rfl⟩,
    (fit_clamp (contains_train s T hT) _ _).mpr he⟩

theorem view_support {u : Channels} (hu : u ∈ imagePairs s N) :
    u ∈ admissiblePairs W s N ε η v ↔ feasible (view W s N ε η v) u := by
  have hm := image_order s hu
  change (u ∈ imagePairs s N ∧ _) ↔ (_ ∧ _)
  rw [and_iff_right hu]
  exact (fit_clamp hm _ _).trans (and_iff_right hm).symm

include hs
include hfit in
theorem computable_cap : hullRadius W s H N ε η v ≤ localRadius W s N ε η v H := by
  let C := view W s N ε η v
  have h := (support_shape W s hfit).sum
  obtain ⟨x,hx,ex⟩ := h.low
  obtain ⟨y,hy,ey⟩ := h.high
  have h₁ := (abs_le.mp (in_interval C ((view_support W s hx.1).mp hx)).sum).1
  have h₂ := (abs_le.mp (in_interval C ((view_support W s hy.1).mp hy)).sum).2
  rw [hullRadius,localRadius]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (end_time hs).1 (Buried.lag_pos a s.property.1).le)
  rw [halfRange,rangeSize,←ex,←ey]
  change _ ≤ halfWidth C
  linarith only [h₁,h₂]

theorem exact_when_on_image (hi : inImage W s N ε η v) :
    hullRadius W s H N ε η v = localRadius W s N ε η v H := by
  have h := image_consistent W s hi
  apply le_antisymm (computable_cap W s hs h)
  let C := view W s N ε η v
  have hl := left_nonneg C hi.1
  have hr := right_nonneg C hi.1
  have h₀ : -leftCost C ≤ rightCost C := (neg_nonpos.mpr hl).trans hr
  obtain ⟨T,hT,ht,et⟩ := train_range W s N ε η v hi _ (left_mem_Icc.mpr h₀)
  obtain ⟨U,hU,hu,eu⟩ := train_range W s N ε η v hi _ (right_mem_Icc.mpr h₀)
  have hx := (view_support W s ((train_image s N).mpr ⟨T,hT,rfl⟩)).mpr ht
  have hy := (view_support W s ((train_image s N).mpr ⟨U,hU,rfl⟩)).mpr hu
  have hm := maximum_change (support_shape W s h).sum hx hy
  rw [et,eu] at hm
  rw [hullRadius,localRadius]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (end_time hs).1 (Buried.lag_pos a s.property.1).le)
  rw [halfRange,halfWidth]
  linarith only [hm]

include ha hp he hh hfit
theorem definitely_positive :
    (∀ U : Buried.Train a, U.points.length=N → canRead W s P U ξ ε η v →
      0 < observedError P Φ U ξ z H) ↔
    hullRadius W s H N ε η v < numerical (hullEstimate W s P Φ H N ε η v) := by
  constructor
  · intro h
    obtain ⟨U,hU,h₁,_,h₂⟩ := low_error W s P ξ z Φ hs ha hp he hh hfit
    linarith only [h U hU h₁,h₂]
  intro h U hU h₁
  linarith only [h,(abs_le.mp (certified_hull W s P ξ z Φ U hs ha hp hU he hh h₁).signed).1]

theorem definitely_negative :
    (∀ U : Buried.Train a, U.points.length=N → canRead W s P U ξ ε η v →
      observedError P Φ U ξ z H < 0) ↔
    numerical (hullEstimate W s P Φ H N ε η v) < -hullRadius W s H N ε η v := by
  constructor
  · intro h
    obtain ⟨U,hU,h₁,_,h₂⟩ := high_error W s P ξ z Φ hs ha hp he hh hfit
    linarith only [h U hU h₁,h₂]
  intro h U hU h₁
  linarith only [h,(abs_le.mp (certified_hull W s P ξ z Φ U hs ha hp hU he hh h₁).signed).2]

theorem sharp_magnitude :
    (∀ U : Buried.Train a, U.points.length=N → canRead W s P U ξ ε η v →
      |observedError P Φ U ξ z H| ≤ K) ↔
    |numerical (hullEstimate W s P Φ H N ε η v)| + hullRadius W s H N ε η v ≤ K := by
  simpa only [localScalar,sub_zero] using
    (hull_scalar W s P ξ z Φ (K:=K) hs ha hp he hh hfit 0)

end Kasumi.Interaction
#print axioms Kasumi.Interaction.image_consistent
#print axioms Kasumi.Interaction.view_support
#print axioms Kasumi.Interaction.computable_cap
#print axioms Kasumi.Interaction.exact_when_on_image
#print axioms Kasumi.Interaction.definitely_positive
#print axioms Kasumi.Interaction.definitely_negative
#print axioms Kasumi.Interaction.sharp_magnitude
