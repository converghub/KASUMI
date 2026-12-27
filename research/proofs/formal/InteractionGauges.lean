import InteractionSignals
import FanHistory
import InteractionSource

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


def frictionGauge : Buried.Gauge := fun q => EulerRay.friction q (autonomous q)

theorem probe_regular (v : Fan.Probe) (i : I) : RegularGauge (Fan.probe v i) := by
  intro q hq
  have h := hq i
  exact ((((((v.ct.comp (h.velocity 2)).add (v.cn.comp (h.velocity 0))).add
    (continuous_const.mul (h.velocity 1))).add (continuous_const.mul ((h.velocity 1).pow 2))).mul
      h.rho).add (continuous_const.mul h.pressure)).add continuous_const

theorem power_regular (t : ℝ) (i : I) (n : ℕ) : RegularGauge (pressureGauge t i (·^n)) := by
  intro q hq
  exact continuous_const.mul ((continuous_const.mul (hq i).pressure).pow n)

theorem friction_regular : RegularGauge frictionGauge := by
  intro q hq
  exact continuous_finset_sum Finset.univ fun i _ => heat_cont hq i

theorem inner_regular (e : EOS) (i : I) :
    RegularGauge (fun q => FrontHeat.U e (q i)) := by
  intro q hq
  exact inner_cont (hq i) e

variable (P : FlowData) (z : ℝ) (h : Admits a p)

theorem friction_cell (t : ℝ) :
    cell h P.D P.B z P.α t frictionGauge =
      frictionAt h P.D P.B z P.α 1 t + frictionAt h P.D P.B z P.α (-1) t := by
  have he (r : ℝ) : interiorHalf h P.D P.B z P.α r t frictionGauge +
      edgeHalf P.D P.B z r t frictionGauge = frictionAt h P.D P.B z P.α r t := by
    simp only [interiorHalf,edgeHalf,sectionOf,intervalIntegral.integral_const_mul,frictionAt,
      Fan.volume,mul_add,MovingPatch.drag,physical,patch,frictionGauge]
  rw [cell,add_add_add_comm,he,he]

theorem friction_cell_cont (t : ℝ) (ht : t ∈ times a) :
    cell h P.D P.B z P.α t frictionGauge = 4*(p+7)+8*excess a p*thin t := by
  rw [friction_cell P z h,drag_rate h P.D P.B z P.α 1 (by norm_num) ht,
    drag_rate h P.D P.B z P.α (-1) (by norm_num) ht]
  ring

end Kasumi.Interaction
#print axioms Kasumi.Interaction.probe_regular
#print axioms Kasumi.Interaction.power_regular
#print axioms Kasumi.Interaction.friction_regular
#print axioms Kasumi.Interaction.inner_regular
#print axioms Kasumi.Interaction.friction_cell
#print axioms Kasumi.Interaction.friction_cell_cont
