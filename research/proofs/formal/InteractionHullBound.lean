import InteractionHullReport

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

theorem hull_error {g c : ℝ} {S : Set Channels} {v : Channels} {X Y : Components}
    (hc : 0 ≤ c) (hg : c ≤ g) (h : HullDeltas g c S v X Y) (hv : MarginBox S v) :
    Within (g * halfRange S) X Y := by
  have hn := hc.trans hg
  have h₀ := mul_nonneg hn ((abs_nonneg _).trans hv.axis)
  constructor
  · rw [h.work]
    exact blend_cost hc hg (by rw [abs_neg,abs_of_nonneg hc]) hv.first hv.second
  · rw [h.shock,abs_mul,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left hv.first hn
  · rw [h.friction]
    exact blend_cost hc hg (abs_of_nonneg hc) hv.sum hv.axis
  · rw [h.space,abs_mul,abs_neg,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left hv.sum hn
  · rwa [h.time,sub_self,abs_zero]
  rwa [h.iterate,sub_self,abs_zero]

include hs hn hp
theorem hull_certificate {S : Set Channels} (h : OrderedWidths S) (hv : expected T s ∈ S) :
    Certificate P ξ z Φ T H (hullReport P Φ s H N S) (shockSlope a s H.sum * halfRange S) := by
  have hd := weak_hull_delta P Φ s T ξ z hs hn hp S
  obtain ⟨h₁,h₂⟩ := slope_bounds (a:=a) s.property.1 (end_time hs).1
  have hb := hull_error h₁ h₂ hd (center_margins h hv)
  have hsum := hb.space
  rw [hd.space,←hull_total hd,last_three P Φ T ξ z hs hp] at hsum
  exact ⟨hb,hull_closure P Φ s T z hs hn hp S,hd.time,hd.iterate,hsum,absolute_bounds hsum⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.hull_error
#print axioms Kasumi.Interaction.hull_certificate
