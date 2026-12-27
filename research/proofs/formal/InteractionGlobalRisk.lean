import InteractionSaddle
import InteractionMasked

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

include hs ha hp he hh

theorem signed_minimax :
    (∃ E : Channels → ℝ, ∀ v, localScalar W s P ξ z Φ H N ε η K v (E v)) ↔
      threshold W H N ε η ≤ K := by
  constructor
  · rintro ⟨E,hE⟩
    obtain ⟨w,hi,hb⟩ := worst_data W s N ε η hs he hh
    rw [←hb]
    exact (local_scalar_minimax W s P ξ z Φ hs ha hp he hh hi).mp ⟨E w,hE w⟩
  intro hk
  refine ⟨fun w => numerical (certify W s P Φ H N ε η w),?_⟩
  intro w U hU hw
  exact (certified W s P ξ z Φ U hs ha hp hU he hh hw).signed.trans
    ((full_cap W s _ _ _ w hs).trans hk)

theorem joint_certified_minimax :
    (∃ E : Channels → Components, ∀ v, localJoint W s P ξ z Φ H N ε η K v (E v)) ↔
      threshold W H N ε η ≤ K := by
  constructor
  · rintro ⟨E,hE⟩
    obtain ⟨w,hi,hb⟩ := worst_data W s N ε η hs he hh
    rw [←hb]
    exact (local_joint_minimax W s P ξ z Φ hs ha hp he hh hi).mp ⟨E w,hE w⟩
  intro hk
  refine ⟨certify W s P Φ H N ε η,?_⟩
  intro w U hU hw
  exact looser (certified W s P ξ z Φ U hs ha hp hU he hh hw).all
    ((full_cap W s _ _ _ w hs).trans hk)

theorem complete_minimax :
    (∃ E : Channels → Components, ∀ v, ∀ U : Buried.Train a, U.points.length=N →
      canRead W s P U ξ ε η v → Certificate P ξ z Φ U H (E v) K) ↔
      threshold W H N ε η ≤ K := by
  constructor
  · rintro ⟨E,hE⟩
    exact (joint_certified_minimax W s P ξ z Φ hs ha hp he hh).mp
      ⟨E,fun w U hU hw => (hE w U hU hw).all⟩
  intro hk
  refine ⟨certify W s P Φ H N ε η,?_⟩
  intro w U hU hw
  have h := certified W s P ξ z Φ U hs ha hp hU he hh hw
  have hle := (full_cap W s _ _ _ w hs).trans hk
  exact ⟨looser h.all hle,h.closed,h.time,h.iterate,h.signed.trans hle,
    absolute_bounds (h.signed.trans hle)⟩

include hn in
theorem pooled_certificate {Ξ : Type*} [MeasurableSpace Ξ] (U : Aperture a Ξ)
    (s' : Instant a) {ξ' ε' η' : ℝ} (hU : exposure W = exposure U)
    (he' : 0 ≤ ε') (hh' : 0 ≤ η') (hb : ε+η=ε'+η') (h : canRead U s' P T ξ' ε' η' v) :
    Certificate P ξ' z Φ T H (certify W s P Φ H N ε η v) (localRadius W s N ε η v H) :=
  certified W s P ξ' z Φ T hs ha hp hn he hh
    ((shape_equivalent W s P ξ' ha he hh T v U s' ξ' hU he' hh' hb).mpr h)

end Kasumi.Interaction
#print axioms Kasumi.Interaction.signed_minimax
#print axioms Kasumi.Interaction.joint_certified_minimax
#print axioms Kasumi.Interaction.complete_minimax
#print axioms Kasumi.Interaction.pooled_certificate
