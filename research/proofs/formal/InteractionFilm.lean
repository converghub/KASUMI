import InteractionSameState
import FanFiniteRisk
import InteractionCertified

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

open BuriedFV (Components Within closeSum)
variable (P : FlowData) (Φ : Advance) {H : List ℝ} {N : ℕ} (s : Instant a)
    (T : Buried.Train a) (ξ z : ℝ) (hs : Schedule a 0 H) (hn : T.points.length=N)
    (hp : Fan.positive (resultT a P.α Φ H))
variable (i : I) {ε K : ℝ}

def velocityFit (u ε : ℝ) (y : Fin N → ℝ) :=
  ∀ k : Fin N, let X := probePoint a P.D ξ u k.val 1
    |y k - (stateAt P T ξ u X z i).v 2| ≤ ε

def fullFilm (u ε : ℝ) (W : MovieZ) :=
  ∀ i z, ∀ t ∈ Icc u (window a), ∀ X, |W i z t X-(stateAt P T ξ t X z i).v 2| ≤ ε

theorem velocity_fit (y : Fin N → ℝ) :
    velocityFit P T ξ z i s ε y ↔ finiteFit P.D P.B z P.α i ξ T s ε y := by
  simp only [velocityFit,finiteFit,laboratoryZ,fun X => (exact_state P T ξ X z s.property).1]

theorem film_fit (W : MovieZ) :
    fullFilm P T ξ s ε W ↔ movieFit T P.D P.B P.α ξ s ε W := by
  unfold fullFilm movieFit surveyedZ laboratoryZ
  apply forall_congr'
  intro j
  apply forall_congr'
  intro z
  apply forall_congr'
  intro t
  apply forall_congr'
  intro h
  have ht : t ∈ times a := ⟨s.property.1.trans h.1,h.2⟩
  simp only [fun X => (exact_state P T ξ X z ht).1]

include hs hn hp
theorem baseline_bound {v : Channels}
    (h : Within K (Fan.actual P.D P.B z P.α P.L P.hL T implicitRule H)
      (estimate a P.α P.L implicitRule H N s v)) :
    Certificate P ξ z Φ T H (baseline P Φ s H N v) K := by
  have h₀ := baseline_eq P Φ s T ξ z hs hn hp
  have ht : (weakComponents P T ξ z Φ H).time = (baseline P Φ s H N v).time := by
    rw [←h₀]
    rfl
  have hi : (weakComponents P T ξ z Φ H).iterate = (baseline P Φ s H N v).iterate := by
    rw [←h₀]
    rfl
  have h₁ : Within K (weakComponents P T ξ z Φ H) (baseline P Φ s H N v) := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [terms_eq P T ξ z hs];exact h.work
    · rw [terms_eq P T ξ z hs];exact h.shock
    · rw [terms_eq P T ξ z hs];exact h.friction
    · exact h.space
    · exact h.time
    rw [hi,sub_self,abs_zero]
    exact (abs_nonneg _).trans h.shock
  have hb : |observedError P Φ T ξ z H - numerical (baseline P Φ s H N v)| ≤ K := by
    rw [←last_three P Φ T ξ z hs hp,numerical,numerical,ht,hi,
      add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
    exact h₁.space
  exact ⟨h₁,baseline_close P Φ s T z hs hn hp v,ht,hi,hb,absolute_bounds hb⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.velocity_fit
#print axioms Kasumi.Interaction.film_fit
#print axioms Kasumi.Interaction.baseline_bound
