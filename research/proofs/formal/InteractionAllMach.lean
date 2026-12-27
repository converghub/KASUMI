import InteractionSolution
import FanFamily
import BuriedFVObservation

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

variable {U M : ℝ} (hU : 1 < U)
def machRange : Range := ⟨pressureRatio U,pressureRatio U+1,ratio_strong hU,by linarith⟩

theorem mach_admits : Admits (machRange hU) (pressureRatio U) := ⟨le_rfl,(machRange hU).valid⟩

def repeatFront (N : ℕ) := BuriedFV.replicate N (mach_admits hU)

theorem all_mach (ξ : ℝ) (N : ℕ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
    (α : ℝ) (ha : α ≠ 0) (r : ℝ) (hr : r^2=1)
    (ht : t ∈ times (machRange hU)) (i : I) (hm : 0 ≤ M) :
    let T := repeatFront hU N
    T.points.length=N ∧
    ∃ Q : FlowData, ∃ z : ℝ, Q.α=α ∧ Q.L=L ∧ Q.D=r ∧ WeakSolution Q T ξ ∧ Vortical Q T ξ ∧
      ∀ k : Index T, TracedShock Q T ξ k r t (0,z) ∧
        speedMach (before (t:=t) (ok T k) Q.D Q.B z Q.α r i) = M ∧
        ∀ j, frontMach r Q.D (T.points.get k) (before (t:=t) (ok T k) Q.D Q.B z Q.α r j) = U := by
  let T := repeatFront hU N
  obtain ⟨B,z,hz⟩ := any_phase (mach_admits hU) α r t i hm
  let Q : FlowData := ⟨r,B,α,L,hL⟩
  obtain ⟨hw,hv⟩ := vortical_solution Q T ξ ha
  refine ⟨BuriedFV.copies N _,Q,z,rfl,rfl,rfl,hw,hv,?_⟩
  intro k
  refine ⟨physical_shock Q T ξ k r t (0,z) hr ht,?_,?_⟩
  · have hcopy (p : ℝ) (hp : Admits (machRange hU) p) (he : p = pressureRatio U) :
        speedMach (before (t:=t) hp r B z α r i) = M := by subst p; exact hz
    exact hcopy _ (ok T k) (List.mem_replicate.mp (List.get_mem T.points k)).2
  intro j
  have he : T.points.get k = pressureRatio U :=
    (List.mem_replicate.mp (List.get_mem T.points k)).2
  rw [frontMach,normal_mach (ok T k) _ _ _ _ _ hr,he,
    show (3*pressureRatio U+1)/4=U^2 by unfold pressureRatio;ring,Real.sqrt_sq (by linarith)]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.mach_admits
#print axioms Kasumi.Interaction.all_mach
