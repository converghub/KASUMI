import InteractionGauges
import InteractionTime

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


variable (P : FlowData) (T : Buried.Train a) (ξ z : ℝ)

theorem unpack (F : ∀ p, Admits a p → ℝ) :
    Buried.measured T F = ∑ k : Index T, F (T.points.get k) (ok T k) := by
  classical
  let f := fun p => if h : Admits a p then F p h else 0
  rw [Buried.transform T F f (by intro p hp; simp only [f,dif_pos hp]),←flat_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [f,dif_pos (ok T k)]

theorem friction_finite (h : Admits a p) (ht : t ∈ times a) :
    IntervalIntegrable (fun u => cell h P.D P.B z P.α u frictionGauge) MeasureTheory.volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht.1]
  have hc : Continuous (fun u => 4*(p+7)+8*excess a p*thin u) :=
    continuous_const.add (continuous_const.mul continuous_thin)
  exact hc.continuousOn.congr (fun _ hu => friction_cell_cont P z h _ ⟨hu.1,hu.2.trans ht.2⟩)

def accumulated (t : ℝ) := ∫ u in (0:ℝ)..t, signal P T ξ z u frictionGauge

theorem integrated_friction (ht : t ∈ times a) :
    accumulated P T ξ z t = readDrag P.D P.B z P.α T t := by
  rw [accumulated,readDrag,unpack]
  simp only [Fan.drag,whole]
  rw [←intervalIntegral.integral_finset_sum
    (f:=fun k : Index T => fun u =>
      frictionAt (ok T k) P.D P.B z P.α 1 u + frictionAt (ok T k) P.D P.B z P.α (-1) u)]
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro u hu
    dsimp only
    rw [sample_equals P T ξ z _ friction_regular (show u ∈ times a from ⟨hu.1,hu.2.trans ht.2⟩),
      Fan.read,unpack]
    exact Finset.sum_congr rfl fun k _ => friction_cell P z (ok T k) u
  intro k _
  simpa only [friction_cell P z (ok T k)] using friction_finite P z (ok T k) ht

def record (n : ℕ) : Fan.History a n where
  count := T.points.length
  probes := fun z s i v => signal P T ξ z s (Fan.probe v i)
  powers := fun z s i m => signal P T ξ z s (pressureGauge s i (·^(m:ℕ)))
  drag := fun z s => accumulated P T ξ z s

theorem record_eq (n : ℕ) :
    record P T ξ n = history P.D P.B P.α T n := by
  unfold record history
  congr 1
  · funext z s i v
    exact sample_equals P T ξ z _ (probe_regular v i) s.property
  · funext z s i m
    exact sample_equals P T ξ z _ (power_regular s i m.val) s.property
  funext z s
  exact integrated_friction P T ξ z s.property

theorem record_iff (S : Buried.Train a) {n : ℕ} (hn : 1 ≤ n) :
    record P S ξ n = record P T ξ n ↔ Buried.Matches n S T := by
  rw [record_eq,record_eq,observation_iff _ _ _ hn]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.unpack
#print axioms Kasumi.Interaction.friction_finite
#print axioms Kasumi.Interaction.integrated_friction
#print axioms Kasumi.Interaction.record_eq
#print axioms Kasumi.Interaction.record_iff
