import InteractionBaseline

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

/-- The friction correction is chosen so that all corrected terms still
sum to the actual computed update, even when the interval is one-sided. -/
def recenter (g c d : ℝ) (Y : Components) : Components where
  compression := Y.compression+(g-2*c)*d
  shock := Y.shock+g*d
  friction := Y.friction+(2*c-g)*d
  space := Y.space-g*d
  time := Y.time
  iterate := Y.iterate

def posterior (H : List ℝ) (N : ℕ) (C : DataBall) :=
  recenter (shockSlope a s H.sum) (dragSlope a s H.sum) (adjust C)
    (baseline P Φ s H N C.center)

theorem recenter_exact (g c d : ℝ) (Y : Components) : closeSum (recenter g c d Y) = closeSum Y := by
  simp only [closeSum,recenter]
  ring

include hs hn hp in
theorem posterior_close (C : DataBall) :
    closeSum (posterior P Φ s H N C) = trialGain P.D P.B z P.α P.L P.hL T Φ H := by
  rw [posterior,recenter_exact,baseline_close P Φ s T z hs hn hp]

structure Deltas (g c : ℝ) (C : DataBall) (v : Channels) (X Y : Components) : Prop where
  work : X.compression-Y.compression =
    -c*(v.1-C.center.1-adjust C)+(g-c)*(v.2-C.center.2-adjust C)
  shock : X.shock-Y.shock = g*(v.1-C.center.1-adjust C)
  friction : X.friction-Y.friction =
    c*(together v-together C.center-adjust C)+(g-c)*adjust C
  space : X.space-Y.space = -g*(together v-together C.center-adjust C)
  time : X.time = Y.time
  iterate : X.iterate = Y.iterate

theorem report_delta (H : List ℝ) (N : ℕ) (C : DataBall) (v : Channels) :
    Deltas (shockSlope a s H.sum) (dragSlope a s H.sum) C v
      (baseline P Φ s H N v) (posterior P Φ s H N C) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := estimate_delta P.α P.L implicitRule a N s H v C.center
  refine ⟨?_,?_,?_,?_,h₅,rfl⟩ <;> simp only [posterior,recenter,baseline,together]
  · linear_combination h₁
  · linear_combination h₂
  · linear_combination h₃
  linear_combination h₄

theorem numerical_delta {g c : ℝ} {C : DataBall} {v : Channels} {X Y : Components}
    (h : Deltas g c C v X Y) :
    numerical X-numerical Y = -g*(together v-together C.center-adjust C) := by
  rw [numerical,numerical,h.time,h.iterate,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  exact h.space

end Kasumi.Interaction
#print axioms Kasumi.Interaction.recenter_exact
#print axioms Kasumi.Interaction.posterior_close
#print axioms Kasumi.Interaction.report_delta
#print axioms Kasumi.Interaction.numerical_delta
