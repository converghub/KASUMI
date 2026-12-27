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

def policyAdvance (a : Range) (σ : Policy) : Advance := fun t δ U =>
  stage a t δ ((U 0+U 1)/2) (U 0-U 1) (σ t δ)

theorem recover_modes (c d : ℝ) :
    (Fan.profile c d 0+Fan.profile c d 1)/2=c ∧ Fan.profile c d 0-Fan.profile c d 1=d := by
  norm_num [Fan.profile,mode,s]
  constructor <;> ring

variable (σ : Policy)
theorem run_policy (a : Range) (H : List ℝ) (t c d : ℝ) :
    runSteps (policyAdvance a σ) t H (Fan.profile c d) =
      Fan.profile (c*product σ meanScale t H) (d*product σ (gapScale a) t H) := by
  induction H generalizing t c d with
  | nil => simp [runSteps,product]
  | cons δ H ih =>
    rw [runSteps,policyAdvance,(recover_modes c d).1,(recover_modes c d).2,stage,
      ih,product,product,mul_assoc,mul_assoc]

theorem final_policy (H : List ℝ) :
    resultT a P.α (policyAdvance a σ) H = finalT a P.α σ H :=
  run_policy σ a H 0 _ _

theorem policy_gain (H : List ℝ) :
    trialGain P.D P.B z P.α P.L P.hL T (policyAdvance a σ) H =
      computed P.D P.B z P.α P.L P.hL T σ H := by
  rw [trialGain,final_policy,computed,finalCell]

theorem policy_bridge (H : List ℝ) :
    weakComponents P T ξ z (policyAdvance a σ) H = byPolicy P T ξ z σ H := by
  rw [weakComponents,policy_gain]
  rfl

include hs
theorem policy_positive : Fan.positive (resultT a P.α (policyAdvance a σ) H) := by
  rw [final_policy]
  exact final_positive P.α σ hs

theorem policy_cooled (hn : 0 < T.points.length) (ht : 0 < H.sum) :
    observedError P (policyAdvance a σ) T ξ z H < -16*H.sum*T.points.length := by
  rw [observedError,policy_gain,computed_formula _ _ _ _ _ _ _ _ hs,
    gain_identity P T ξ z (end_time hs),pressure_gain _ _ _ _ _ _ _ _ ht.le]
  have ha : (T.points.length:ℝ) < Buried.powers T.points 1 := by
    apply lt_of_lt_of_le _ (mean_bounds a _ T.valid).1
    exact lt_mul_of_one_lt_left (by positivity) a.strong
  have hp := mul_nonpos_of_nonneg_of_nonpos (scaled_pos P.α T hn).le
    (sub_nonpos.mpr (product_bounds σ hs).2)
  linarith only [hp,mul_lt_mul_of_pos_left ha ht]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.recover_modes
#print axioms Kasumi.Interaction.run_policy
#print axioms Kasumi.Interaction.final_policy
#print axioms Kasumi.Interaction.policy_gain
#print axioms Kasumi.Interaction.policy_bridge
#print axioms Kasumi.Interaction.policy_positive
#print axioms Kasumi.Interaction.policy_cooled
