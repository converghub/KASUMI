import InteractionPosterior
import InteractionPrior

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
variable (W : Aperture a Ω) (s : Instant a) (N : ℕ) (ε η : ℝ) (v : Channels)

def view : DataBall where
  low := lowPair a N s
  high := highPair a N s
  center := clampPair (lowPair a N s) (highPair a N s) (reducePair (response W s) v)
  inside := inside_clamp (pair_interval a N s) _
  remaining := (ε+η)/mass (response W s) - gap₁ (reducePair (response W s) v)
    (clampPair (lowPair a N s) (highPair a N s) (reducePair (response W s) v))

def localRadius (H : List ℝ) :=
  shockSlope a s H.sum * halfWidth (view W s N ε η v)

theorem full_cap {H : List ℝ} (hs : Schedule a 0 H) :
    localRadius W s N ε η v H ≤ threshold W H N ε η := by
  rw [localRadius,threshold_eq W s hs,risk]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (end_time hs).1
    (Buried.lag_pos a s.property.1).le)
  apply (spread_cap _).trans
  exact min_le_min (sub_le_self _ (gap_nonneg _ _)) (pair_width a N s).le

theorem in_view (P : FlowData) (T : Buried.Train a) (ξ : ℝ) (ha : P.α ≠ 0)
    (hn : T.points.length=N) (he : 0 ≤ ε) (hh : 0 ≤ η) :
    canRead W s P T ξ ε η v ↔ feasible (view W s N ε η v) (expected T s) := by
  have hx := contains_train s T hn
  rw [normalized W s P T ξ 0 ha he hh,signals_exact s.property _ _ _ _ ha,fit_clamp hx,
    feasible]
  exact (and_iff_right hx).symm

end Kasumi.Interaction
#print axioms Kasumi.Interaction.full_cap
#print axioms Kasumi.Interaction.in_view
