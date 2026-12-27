import InteractionHullRange
import InteractionConditional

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
variable (h : consistent W s N ε η v)

include hs ha hp he hh h
theorem hull_joint_minimax :
    (∃ Y, localJoint W s P ξ z Φ H N ε η K v Y) ↔ hullRadius W s H N ε η v ≤ K := by
  constructor
  · rintro ⟨Y,hY⟩
    obtain ⟨U,hU,h₁,h₂,_⟩ := high_error W s P ξ z Φ hs ha hp he hh h
    obtain ⟨V,hV,h₃,h₄,_⟩ := low_error W s P ξ z Φ hs ha hp he hh h
    have hl := (abs_le.mp (hY U hU h₁).space).2
    have hu := (abs_le.mp (hY V hV h₃).space).1
    linarith only [hl,hu,h₂,h₄]
  intro hk
  exact ⟨hullEstimate W s P Φ H N ε η v,fun U hU hv =>
    looser (certified_hull W s P ξ z Φ U hs ha hp hU he hh hv).all hk⟩

theorem hull_scalar (y : ℝ) :
    localScalar W s P ξ z Φ H N ε η K v y ↔
      |numerical (hullEstimate W s P Φ H N ε η v) - y| + hullRadius W s H N ε η v ≤ K := by
  constructor
  · intro hy
    obtain ⟨U,hU,h₁,_,h₂⟩ := high_error W s P ξ z Φ hs ha hp he hh h
    obtain ⟨V,hV,h₃,_,h₄⟩ := low_error W s P ξ z Φ hs ha hp he hh h
    have hl := (abs_le.mp (hy U hU h₁)).2
    have hu := (abs_le.mp (hy V hV h₃)).1
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> linarith only [hl,hu,h₂,h₄]
  intro hk U hU h₁
  have hb := (certified_hull W s P ξ z Φ U hs ha hp hU he hh h₁).signed
  exact (abs_sub_le _ (numerical (hullEstimate W s P Φ H N ε η v)) _).trans
    ((add_le_add_right hb _).trans ((add_comm _ _).trans_le hk))

theorem hull_scalar_minimax :
    (∃ y, localScalar W s P ξ z Φ H N ε η K v y) ↔ hullRadius W s H N ε η v ≤ K := by
  simp only [hull_scalar W s P ξ z Φ hs ha hp he hh h]
  constructor
  · rintro ⟨y,hy⟩
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hy
  intro hk
  exact ⟨numerical (hullEstimate W s P Φ H N ε η v),by rwa [sub_self,abs_zero,zero_add]⟩



theorem full_hull_minimax :
    (∃ Y : Components, ∀ T : Buried.Train a, T.points.length=N → canRead W s P T ξ ε η v →
      Certificate P ξ z Φ T H Y K) ↔ hullRadius W s H N ε η v ≤ K := by
  constructor
  · rintro ⟨Y,hY⟩
    exact (hull_joint_minimax W s P ξ z Φ hs ha hp he hh h).mp
      ⟨Y,fun T hT hv => (hY T hT hv).all⟩
  intro hk
  refine ⟨hullEstimate W s P Φ H N ε η v,?_⟩
  intro T hT hv
  have hh' := certified_hull W s P ξ z Φ T hs ha hp hT he hh hv
  exact ⟨looser hh'.all hk,hh'.closed,hh'.time,hh'.iterate,hh'.signed.trans hk,
    absolute_bounds (hh'.signed.trans hk)⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.hull_joint_minimax
#print axioms Kasumi.Interaction.hull_scalar
#print axioms Kasumi.Interaction.hull_scalar_minimax
#print axioms Kasumi.Interaction.full_hull_minimax
