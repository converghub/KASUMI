import FanResidual

/-! One or two CG steps per backward solve suffice along the whole projected path. For an arbitrary thermal solver the monitored signed correction closes the six-term ledger and the residual recursion bounds every temperature component. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open BuriedFV (quad Cell ConservesAverage)
open PhaseDrag (lap heat force)
open EulerRay (vel)
open PhaseAffine (dot)
variable {a : Range} {p t : ℝ}
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

open BuriedFV (temperatureOf weight weight_pos col norm2 diss)

open WeightedGraph (pair op mean)
open FullKrylov (space grade Minimizes)
variable {δ c d : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ)
variable {U W R : Temp} {q : Cell}

variable (Φ : Advance) {H : List ℝ} (hs : Schedule a t H)
open Buried (Train)
open BuriedFV (Components Within closeSum)

include hs in
theorem cg_profile (n : ℕ) (hn : n=1 ∨ n=2) :
    runSteps (runCG a n) t H (profile c d)=
    profile (c*product implicitRule meanScale t H) (d*product implicitRule (gapScale a) t H) := by
  induction H generalizing t c d with
  | nil => simp [runSteps,product]
  | cons δ H ih =>
    obtain ⟨h₁,h₂⟩ := schedule_step hs
    have hh : runCG a n t δ (profile c d)=stage a t δ c d none := by
      rcases hn with rfl|rfl
      · exact single_cg h₁ c d
      exact matrix_injective h₁.time h₁.step a
        ((cg_two h₁.time h₁.step a (profile c d)).trans (exact_mode h₁ c d).symm)
    rw [runSteps,hh,stage,ih h₂,product,product,implicitRule,mul_assoc,mul_assoc]

variable (hs₀ : Schedule a 0 H) (T : Train a)
def resultT (a : Range) (α : ℝ) (Φ : Advance) (H : List ℝ) :=
  runSteps Φ 0 H (initialT a α)
def trialGain (Φ : Advance) (H : List ℝ) :=
  T.points.length*volumeGain D B z α L hL a H.sum (row a D B z H.sum (resultT a α Φ H))
def signedError (a : Range) (α : ℝ) (Φ : Advance) (H : List ℝ) :=
  monitor a Φ (inertia a) 0 H (initialT a α) 0
def monitoredBound (a : Range) (α : ℝ) (Φ : Advance) (H : List ℝ) :=
  monitor a Φ peak 0 H (initialT a α) 0
def physicalTotal (Φ : Advance) (H : List ℝ) : Components :=
  {actual D B z α L hL T implicitRule H with
    iterate := trialGain D B z α L hL T Φ H-computed D B z α L hL T implicitRule H}

theorem row_general (ht : 0 ≤ t) (hp : positive U) :
    thermalStore L hL t (row a D B z t U)=inertia a U+size t*(∑ i,L i) := by
  simp only [thermalStore,fun i => row_internal D B z L hL i a t _ hp ht,
    sum_add_distrib,←mul_sum,inertia]

include hs₀
theorem result_cg (n : ℕ) (hn : n=1 ∨ n=2) :
    resultT a α (runCG a n) H=finalT a α implicitRule H :=
  cg_profile hs₀ n hn

theorem monitored_phase :
    ∀ i, |resultT a α Φ H i-finalT a α implicitRule H i| ≤ monitoredBound a α Φ H := by
  rw [←result_cg α hs₀ 2 (Or.inr rfl)]
  exact path_bound Φ hs₀ (fun k => by rw [sub_self,abs_zero])

theorem monitored_signed :
    inertia a (resultT a α Φ H)-inertia a (finalT a α implicitRule H)=signedError a α Φ H := by
  rw [←result_cg α hs₀ 2 (Or.inr rfl)]
  unfold resultT signedError
  rw [path_signed Φ hs₀,sub_self]

variable (hp : positive (resultT a α Φ H))
include hp
theorem monitor_energy :
    trialGain D B z α L hL T Φ H-computed D B z α L hL T implicitRule H=
      T.points.length*signedError a α Φ H := by
  rw [trialGain,computed,←mul_sub,volumeGain,volumeGain,sub_sub_sub_cancel_right,finalCell,
    row_general _ _ _ _ _ (end_time hs₀).1 hp,
    row_general _ _ _ _ _ (end_time hs₀).1 (final_positive α implicitRule hs₀),
    add_sub_add_right_eq_sub,monitored_signed α Φ hs₀]

theorem feedback_sum :
    closeSum (physicalTotal D B z α L hL T Φ H)=trialGain D B z α L hL T Φ H ∧
    (physicalTotal D B z α L hL T Φ H).iterate=T.points.length*signedError a α Φ H ∧
    |(physicalTotal D B z α L hL T Φ H).iterate| ≤
      T.points.length*(16*BuriedFV.density a*monitoredBound a α Φ H) := by
  have he := monitor_energy D B z α L hL Φ hs₀ T hp
  refine ⟨?_,he,?_⟩
  · have hh := exact_sum D B z α L hL T implicitRule hs₀
    simp only [physicalTotal,closeSum,actual,iterationError,sub_self] at hh ⊢
    linarith only [hh]
  change |trialGain D B z α L hL T Φ H-computed D B z α L hL T implicitRule H| ≤ _
  rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),←monitored_signed α Φ hs₀]
  exact mul_le_mul_of_nonneg_left (peak_inertia (monitored_phase α Φ hs₀)) (Nat.cast_nonneg _)

end Kasumi.Fan
#print axioms Kasumi.Fan.cg_profile
#print axioms Kasumi.Fan.row_general
#print axioms Kasumi.Fan.result_cg
#print axioms Kasumi.Fan.monitored_phase
#print axioms Kasumi.Fan.monitored_signed
#print axioms Kasumi.Fan.monitor_energy
#print axioms Kasumi.Fan.feedback_sum
