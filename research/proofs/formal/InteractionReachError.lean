import InteractionImageRange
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

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]
variable (W : Aperture a Ω) (s : Instant a) (P : FlowData) (ξ z : ℝ) (Φ : Advance)
variable {H : List ℝ} {N : ℕ} {ε η K : ℝ} {v : Channels} (T : Buried.Train a)
    (hs : Schedule a 0 H) (ha : P.α≠0) (hp : Fan.positive (resultT a P.α Φ H))
    (hn : T.points.length=N) (he : 0 ≤ ε) (hh : 0 ≤ η)
    (hv : canRead W s P T ξ ε η v)
open BuriedFV (Components Within closeSum)
variable (hi : inImage W s N ε η v)

theorem uniform_shift (C : DataBall) {g y : ℝ} (hg : 0 ≤ g) (hc : 0 ≤ C.remaining)
    (hy : |y| ≤ g*halfWidth C) :
    ∃ d ∈ Icc (-leftCost C) (rightCost C), -g*(d-adjust C)=y := by
  rcases hg.eq_or_lt with he|he
  · have hz : y=0 := abs_eq_zero.mp (le_antisymm (by simpa [←he] using hy) (abs_nonneg _))
    exact ⟨0,⟨neg_nonpos.mpr (left_nonneg C hc),right_nonneg C hc⟩,by rw [←he,hz,neg_zero,zero_mul]⟩
  have hd : |y/g| ≤ halfWidth C := by
    rw [abs_div,abs_of_pos he,div_le_iff₀' he]
    exact hy
  refine ⟨adjust C-y/g,?_,?_⟩
  · rw [adjust]
    rw [abs_le,halfWidth] at hd
    constructor <;> linarith only [hd.1,hd.2]
  field_simp
  ring

include hs ha hp he hh hi
theorem every_error {y : ℝ} (hy : |y| ≤ localRadius W s N ε η v H) :
    let Y := certify W s P Φ H N ε η v
    ∃ U : Buried.Train a, U.points.length=N ∧ canRead W s P U ξ ε η v ∧
      (weakComponents P U ξ z Φ H).space - Y.space = y ∧
      observedError P Φ U ξ z H - numerical Y = y := by
  let C := view W s N ε η v
  have hg : 0 ≤ shockSlope a s H.sum :=
    div_nonneg (end_time hs).1 (Buried.lag_pos a s.property.1).le
  obtain ⟨d,hd,hq⟩ := uniform_shift C hg hi.1 hy
  obtain ⟨U,hU,hf,hu⟩ := train_range W s N ε η v hi d hd
  have he' := data_delta s P ξ z Φ U hs hp hU C
  have hd' : -shockSlope a s H.sum*(together (expected U s)-together C.center-adjust C) = y := by
    change together (expected U s) = together C.center + d at hu
    rw [hu,add_sub_cancel_left,hq]
  refine ⟨U,hU,(in_view W s N ε η v P U ξ ha hU he hh).mpr hf,he'.space.trans hd',?_⟩
  rw [←last_three P Φ U ξ z hs hp]
  exact (numerical_delta he').trans hd'

theorem error_range (y : ℝ) :
    (∃ U : Buried.Train a, U.points.length=N ∧ canRead W s P U ξ ε η v ∧
      observedError P Φ U ξ z H = y) ↔
    |y - numerical (certify W s P Φ H N ε η v)| ≤ localRadius W s N ε η v H := by
  constructor
  · rintro ⟨U,hU,h₁,rfl⟩
    exact (certified W s P ξ z Φ U hs ha hp hU he hh h₁).signed
  intro hy
  obtain ⟨U,hU,h₁,_,h₂⟩ := every_error W s P ξ z Φ hs ha hp he hh hi hy
  exact ⟨U,hU,h₁,sub_left_inj.mp h₂⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.uniform_shift
#print axioms Kasumi.Interaction.every_error
#print axioms Kasumi.Interaction.error_range
