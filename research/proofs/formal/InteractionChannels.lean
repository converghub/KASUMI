import InteractionSection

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

open Filter Topology
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ) (k : Index T)
    (c r : ℝ) (d : Wall) (t : ℝ) (u : Cross)


def lineIntegral (t : ℝ) (u : Cross) (f : Channels → ℝ) :=
  ∫ X in ξ+P.D*t..finish T ξ+P.D*t, sight P T ξ t u f X

def pairAt (t : ℝ) (u : Cross) : Channels :=
  (lineIntegral P T ξ t u Prod.fst,lineIntegral P T ξ t u Prod.snd)

variable (ha : P.α≠0) (ht : t ∈ times a)
include ha ht

theorem first_channel :
    lineIntegral P T ξ t u Prod.fst = 4*lag a t*Buried.testSum T.points rate := by
  rw [lineIntegral,(sensor_section P T ξ t u ha ht Prod.fst rfl).result,
    ←flat_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [level]
  linear_combination 2*(core_allocation (ok T k) t).1

theorem second_channel :
    lineIntegral P T ξ t u Prod.snd = 4*lag a t*Buried.testSum T.points partner := by
  rw [lineIntegral,(sensor_section P T ξ t u ha ht Prod.snd rfl).result,
    ←flat_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [level]
  linear_combination 2*(core_allocation (ok T k) t).2

theorem detector_exact :
    pairAt P T ξ t u = expected T t :=
  Prod.ext (first_channel P T ξ t u ha ht) (second_channel P T ξ t u ha ht)

theorem detector_signals (z : ℝ) :
    pairAt P T ξ t u = signals P.D P.B z P.α T t := by
  rw [detector_exact P T ξ t u ha ht,signals_exact ht _ _ _ _ ha]

theorem detector_rescale {v : ℝ} (hv : v ∈ times a) (z : ℝ) :
    pairAt P T ξ t u = (lag a t/lag a v) • signals P.D P.B z P.α T v := by
  rw [detector_exact P T ξ t u ha ht,signals_exact hv _ _ _ _ ha]
  have hh := Buried.lag_pos a hv.1
  ext <;> simp only [expected,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp <;> ring

end Kasumi.Interaction
#print axioms Kasumi.Interaction.first_channel
#print axioms Kasumi.Interaction.second_channel
#print axioms Kasumi.Interaction.detector_exact
#print axioms Kasumi.Interaction.detector_signals
#print axioms Kasumi.Interaction.detector_rescale
