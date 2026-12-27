import FanOneStep
import FanAssembly

/-! For any thermal update rule and nonuniform grid two residual recursions give a maximum componentwise bound and the exact signed internal-energy error. No exact solve is needed in the monitor. -/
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


abbrev Advance := ℝ → ℝ → Temp → Temp
def peak (U : Temp) := max |U 0| (max |U 1| |U 2|)
def inertia (a : Range) (U : Temp) := ∑ i, mass a i*U i
def runSteps (Φ : Advance) : ℝ → List ℝ → Temp → Temp
  | _,[],U => U
  | t,δ::H,U => runSteps Φ (t+δ) H (Φ t δ U)
def monitor (a : Range) (Φ : Advance) (f : Temp → ℝ) : ℝ → List ℝ → Temp → ℝ → ℝ
  | _,[],_,ε => ε
  | t,δ::H,U,ε => monitor a Φ f (t+δ) H (Φ t δ U)
      ((ε+f (heatDefect a t δ U (Φ t δ U)))/scalar t δ)
def runCG (a : Range) (n : ℕ) : Advance := fun t δ U => cgTemp a t δ U n

theorem peak_bound (U : Temp) : ∀ i, |U i| ≤ peak U := by
  intro i
  fin_cases i <;> simp [peak]

theorem peak_inertia {ε : ℝ} (h : ∀ i, |U i-W i| ≤ ε) :
    |inertia a U-inertia a W| ≤ 16*BuriedFV.density a*ε := by
  rw [inertia,inertia,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b:=∑ i,mass a i*ε) (sum_le_sum ?_) (le_of_eq ?_)
  · intro i _
    rw [←mul_sub,abs_mul,abs_of_pos (mass_pos a i)]
    exact mul_le_mul_of_nonneg_left (h i) (mass_pos a i).le
  norm_num [Fin.sum_univ_three,mass,j]
  ring

theorem inertia_residual (a : Range) (t δ : ℝ) (U W : Temp) :
    inertia a (heatDefect a t δ U W)=scalar t δ*inertia a W-inertia a U := by
  have he (i : I) :
      mass a i*heatDefect a t δ U W i =
        scalar t δ*(mass a i*W i)-mass a i*U i+4*δ*span (t+δ)*lap Buried.mix W i := by
    unfold heatDefect cooling scalar meanScale mass weight
    have hj := SlipShock.j_pos i
    have hρ := BuriedFV.density_pos a
    field_simp
    ring
  simp only [inertia,he,sum_add_distrib,sum_sub_distrib,←mul_sum,
    PhaseDrag.balanced_force Buried.exchange_law.1,mul_zero,add_zero]

variable (Φ : Advance) {H : List ℝ} (hs : Schedule a t H) {Y : Temp}

include hs
theorem path_bound {ε : ℝ} (he : ∀ k, |Y k-U k| ≤ ε) :
    ∀ i, |runSteps Φ t H Y i-runSteps (runCG a 2) t H U i| ≤
      monitor a Φ peak t H Y ε := by
  induction H generalizing t U Y ε with
  | nil => exact he
  | cons δ H ih =>
    obtain ⟨h₁,h₂⟩ := schedule_step hs
    exact ih h₂ (residual_bound h₁.time h₁.step he
      (peak_bound (heatDefect a t δ Y (Φ t δ Y))) (cg_two h₁.time h₁.step a U))

theorem path_signed :
    inertia a (runSteps Φ t H Y)-inertia a (runSteps (runCG a 2) t H U)=
      monitor a Φ (inertia a) t H Y (inertia a Y-inertia a U) := by
  induction H generalizing t U Y with
  | nil => rfl
  | cons δ H ih =>
    obtain ⟨h₁,h₂⟩ := schedule_step hs
    have hz : heatDefect a t δ U (runCG a 2 t δ U)=0 := by
      have hh := (thermal_linear h₁.step).mpr (cg_two h₁.time h₁.step a U)
      exact funext fun i => sub_eq_zero.mpr (hh i)
    have hk := inertia_residual a t δ U (runCG a 2 t δ U)
    rw [hz,show inertia a 0=0 by simp [inertia]] at hk
    rw [runSteps,runSteps,ih h₂,monitor]
    congr 1
    rw [inertia_residual,eq_div_iff (scalar_positive h₁.step t).ne']
    linarith only [hk]

theorem path_cg (hp : positive U) :
    track D B z L hL implicitRule t H (row a D B z t U) q ↔
      q=row a D B z (t+H.sum) (runSteps (runCG a 2) t H U) := by
  induction H generalizing t U with
  | nil => simp [track,runSteps]
  | cons δ H ih =>
    obtain ⟨h₁,h₂⟩ := schedule_step hs
    have hv := solution_positive h₁.time h₁.step hp (cg_two h₁.time h₁.step a U)
    rw [track]
    simp only [implicitRule,transition,backward_cg D B z L hL h₁.time h₁.step hp,exists_eq_left,
      runSteps,runCG,List.sum_cons,←add_assoc]
    exact ih h₂ hv

end Kasumi.Fan
#print axioms Kasumi.Fan.peak_bound
#print axioms Kasumi.Fan.peak_inertia
#print axioms Kasumi.Fan.inertia_residual
#print axioms Kasumi.Fan.path_bound
#print axioms Kasumi.Fan.path_signed
#print axioms Kasumi.Fan.path_cg
