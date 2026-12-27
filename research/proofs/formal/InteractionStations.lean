import InteractionFilm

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
variable (i : I) {ε K : ℝ} (he : 0 ≤ ε) (ha : P.α≠0)

def normalizedZ (y : Fin N → ℝ) (k : ℕ) :=
  (finiteY y k-z*thin s)/amplitudeZ a P.α s

def pointEstimate (H : List ℝ) (ε : ℝ) (y : Fin N → ℝ) :=
  baseline P Φ s H N (gridPair a s
    (fun k : Fin N => midU a (noiseZ a P.α s ε) (normalizedZ P s z y k.val)))

def pointRadius (H : List ℝ) (ε : ℝ) (y : Fin N → ℝ) :=
  radiusU a N H.sum (noiseZ a P.α s ε) (normalizedZ P s z y)

include hs he
theorem station_cap (y : Fin N → ℝ) :
    pointRadius P s z H ε y ≤ radiusZ a N P.α s H.sum ε :=
  radius_limit (noiseZ_nonneg P.α he _ _) _ _ _ (end_time hs).1

include hn hp ha
theorem point_certificate (y : Fin N → ℝ) (hy : velocityFit P T ξ z i s ε y) :
    Certificate P ξ z Φ T H (pointEstimate P Φ s z H ε y) (pointRadius P s z H ε y) := by
  subst N
  have hf := finite_fit T P.D P.B z P.α i ξ s.property ha rfl ((velocity_fit P s T ξ z i y).mp hy)
  have hg := levels_bound (noiseZ_nonneg P.α he a s) T _ P.D P.B z P.α P.L P.hL implicitRule
    hs s.property.1 hf
  exact baseline_bound P Φ s T ξ z hs rfl hp hg

theorem point_fixed (y : Fin N → ℝ) (hy : velocityFit P T ξ z i s ε y) :
    Certificate P ξ z Φ T H (pointEstimate P Φ s z H ε y) (radiusZ a N P.α s H.sum ε) := by
  have h := point_certificate P Φ s T ξ z hs hn hp i he ha y hy
  have hv := station_cap P s z hs he y
  exact ⟨looser h.all hv,h.closed,h.time,h.iterate,h.signed.trans hv,
    absolute_bounds (h.signed.trans hv)⟩

theorem film_certificate (W : MovieZ) (hw : fullFilm P T ξ s ε W) :
    Certificate P ξ z Φ T H
      (pointEstimate P Φ s z H ε (firstFrame P.D z i ξ a N s W)) (radiusZ a N P.α s H.sum ε) :=
  point_fixed P Φ s T ξ z hs hn hp i he ha _ (fun _ => hw i z s (left_mem_Icc.mpr s.property.2) _)

end Kasumi.Interaction
#print axioms Kasumi.Interaction.station_cap
#print axioms Kasumi.Interaction.point_certificate
#print axioms Kasumi.Interaction.point_fixed
#print axioms Kasumi.Interaction.film_certificate
