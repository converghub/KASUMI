import FanFeedback

/-! For any nonnegative sequence of residual tolerances, a common-mode perturbation attains the componentwise and integrated energy bounds simultaneously. This witnesses sharpness among thermal updates measured by these residuals. -/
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


abbrev Tolerance := ℝ → ℝ → ℝ
def saturating (a : Range) (r : Tolerance) : Advance := fun t δ U =>
  runCG a 2 t δ U+(fun _ => r t δ/scalar t δ)
variable (r : Tolerance) (hr : ∀ t δ, 0 ≤ r t δ)

include ht hδ
theorem saturating_residual (U : Temp) :
    heatDefect a t δ U (saturating a r t δ U)=(fun _ => r t δ) := by
  funext i
  rw [heatDefect,←thermal_residual _ hδ,saturating,map_add,runCG,cg_two ht hδ,
    matrix,WeightedGraph.constant,Pi.add_apply,add_sub_cancel_left,
    mul_div_cancel₀ _ (scalar_positive hδ _).ne']

theorem saturating_step {Y : Temp} {ε : ℝ} (he : ∀ i, Y i-U i=ε) :
    ∀ i, saturating a r t δ Y i-runCG a 2 t δ U i=(ε+r t δ)/scalar t δ := by
  have hv : matrix a t δ (runCG a 2 t δ Y-runCG a 2 t δ U)=
      matrix a t δ (fun _ => ε/scalar t δ) := by
    rw [map_sub,runCG,runCG,cg_two ht hδ,cg_two ht hδ,matrix,WeightedGraph.constant]
    funext i
    rw [Pi.sub_apply,rhs,rhs,←sub_div,he]
  have hh := matrix_injective ht hδ a hv
  intro i
  rw [saturating,Pi.add_apply,add_sub_right_comm,add_div]
  exact congrArg (·+r t δ/scalar t δ) (congrFun hh i)

omit ht hδ
include hr hs
theorem saturating_path {Y : Temp} {ε : ℝ} (he : ∀ i, Y i-U i=ε) :
    ∀ i, runSteps (saturating a r) t H Y i-runSteps (runCG a 2) t H U i=
      monitor a (saturating a r) peak t H Y ε := by
  induction H generalizing t Y U ε with
  | nil => exact he
  | cons δ H ih =>
    obtain ⟨h₁,h₂⟩ := schedule_step hs
    have hh := saturating_step (a:=a) h₁.time h₁.step r he
    rw [monitor,saturating_residual h₁.time h₁.step,show peak (fun _ => r t δ)=r t δ by
      simp [peak,abs_of_nonneg (hr _ _)]]
    exact ih h₂ hh

theorem saturating_positive (hu : positive U) :
    positive (runSteps (saturating a r) t H U) := by
  induction H generalizing t U with
  | nil => exact hu
  | cons δ H ih =>
    obtain ⟨h₁,h₂⟩ := schedule_step hs
    apply ih h₂
    intro i
    exact add_pos_of_pos_of_nonneg
      (solution_positive h₁.time h₁.step hu (cg_two h₁.time h₁.step a U) i)
      (div_nonneg (hr t δ) (scalar_positive h₁.step t).le)

omit hs
variable (hs₀ : Schedule a 0 H)
include hs₀
theorem sharp_monitor (T : Train a) :
    let Φ := saturating a r
    (∀ i, resultT a α Φ H i-finalT a α implicitRule H i=monitoredBound a α Φ H) ∧
    (physicalTotal D B z α L hL T Φ H).iterate=
      T.points.length*(16*BuriedFV.density a*monitoredBound a α Φ H) := by
  let Φ := saturating a r
  have hh (i : I) : resultT a α Φ H i-finalT a α implicitRule H i=monitoredBound a α Φ H := by
    rw [←result_cg α hs₀ 2 (Or.inr rfl)]
    exact saturating_path hs₀ r hr (fun _ => sub_self _) i
  have hp : positive (resultT a α Φ H) := saturating_positive hs₀ r hr (initial_positive α a)
  have hw := (feedback_sum D B z α L hL Φ hs₀ T hp).2.1
  rw [←monitored_signed α Φ hs₀,inertia,inertia,←sum_sub_distrib] at hw
  simp only [←mul_sub,hh] at hw
  refine ⟨hh,hw.trans ?_⟩
  apply congrArg (fun e : ℝ => T.points.length*e)
  norm_num [Fin.sum_univ_three,mass,j,Φ]
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.saturating_residual
#print axioms Kasumi.Fan.saturating_step
#print axioms Kasumi.Fan.saturating_path
#print axioms Kasumi.Fan.saturating_positive
#print axioms Kasumi.Fan.sharp_monitor
