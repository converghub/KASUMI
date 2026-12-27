import InteractionReachError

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
variable (hi : inImage W s N ε η v)

def localJoint (H : List ℝ) (N : ℕ) (ε η K : ℝ) (v : Channels) (Y : Components) :=
  ∀ U : Buried.Train a, U.points.length=N → canRead W s P U ξ ε η v →
    Within K (weakComponents P U ξ z Φ H) Y

def localScalar (H : List ℝ) (N : ℕ) (ε η K : ℝ) (v : Channels) (y : ℝ) :=
  ∀ U : Buried.Train a, U.points.length=N → canRead W s P U ξ ε η v →
    |observedError P Φ U ξ z H - y| ≤ K

include hs hi in
theorem radius_nonnegative : 0 ≤ localRadius W s N ε η v H :=
  mul_nonneg (div_nonneg (end_time hs).1 (Buried.lag_pos a s.property.1).le)
    ((abs_nonneg _).trans (adjust_bound _ hi.1))

include hs ha hp he hh hi
theorem local_joint_minimax :
    (∃ Y, localJoint W s P ξ z Φ H N ε η K v Y) ↔ localRadius W s N ε η v H ≤ K := by
  have h₀ := radius_nonnegative W s hs hi
  constructor
  · rintro ⟨Y,hY⟩
    obtain ⟨U,hU,h₁,h₂,_⟩ := every_error W s P ξ z Φ hs ha hp he hh hi (abs_of_nonneg h₀).le
    obtain ⟨V,hV,h₃,h₄,_⟩ := every_error W s P ξ z Φ hs ha hp he hh hi
      ((abs_neg _).trans (abs_of_nonneg h₀)).le
    have hl := (abs_le.mp (hY U hU h₁).space).2
    have hu := (abs_le.mp (hY V hV h₃).space).1
    linarith only [hl,hu,h₂,h₄]
  intro hk
  exact ⟨certify W s P Φ H N ε η v,fun U hU hv =>
    looser (certified W s P ξ z Φ U hs ha hp hU he hh hv).all hk⟩

theorem exact_scalar (y : ℝ) :
    localScalar W s P ξ z Φ H N ε η K v y ↔
      |numerical (certify W s P Φ H N ε η v) - y| + localRadius W s N ε η v H ≤ K := by
  have h₀ := radius_nonnegative W s hs hi
  constructor
  · intro hy
    obtain ⟨U,hU,h₁,_,h₂⟩ := every_error W s P ξ z Φ hs ha hp he hh hi (abs_of_nonneg h₀).le
    obtain ⟨V,hV,h₃,_,h₄⟩ := every_error W s P ξ z Φ hs ha hp he hh hi
      ((abs_neg _).trans (abs_of_nonneg h₀)).le
    have hl := (abs_le.mp (hy U hU h₁)).2
    have hu := (abs_le.mp (hy V hV h₃)).1
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> linarith only [hl,hu,h₂,h₄]
  intro hk U hU h₁
  have hb := (certified W s P ξ z Φ U hs ha hp hU he hh h₁).signed
  exact (abs_sub_le _ (numerical (certify W s P Φ H N ε η v)) _).trans
    ((add_le_add_right hb _).trans ((add_comm _ _).trans_le hk))

theorem local_scalar_minimax :
    (∃ y, localScalar W s P ξ z Φ H N ε η K v y) ↔ localRadius W s N ε η v H ≤ K := by
  simp only [exact_scalar W s P ξ z Φ hs ha hp he hh hi]
  constructor
  · rintro ⟨y,hy⟩
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hy
  intro hk
  exact ⟨numerical (certify W s P Φ H N ε η v),by rwa [sub_self,abs_zero,zero_add]⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.radius_nonnegative
#print axioms Kasumi.Interaction.local_joint_minimax
#print axioms Kasumi.Interaction.exact_scalar
#print axioms Kasumi.Interaction.local_scalar_minimax
