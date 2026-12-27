import InteractionReach
import FanGrid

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

variable {N : ℕ} {v w u : Channels} (s : Instant a)
variable {f g : Fin N → ℝ}

def cartesian (a : Range) (N : ℕ) : Set (Fin N → ℝ) := {p | ∀ k, Admits a (p k)}
def imagePairs (N : ℕ) := gridPair a s '' cartesian a N

theorem compact_grid (a : Range) (N : ℕ) : IsCompact (cartesian a N) := by
  have hh : cartesian a N = univ.pi (fun _ : Fin N => Icc a.lo a.hi) := by
    ext p; exact ⟨fun h k _ => h k, fun h k => h k (mem_univ k)⟩
  rw [hh]
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem continuous_rate (k : Fin N) :
    ContinuousOn (fun p => rate (p k)) (cartesian a N) := by
  have hc := (continuous_apply k (π:=fun _ : Fin N => ℝ)).continuousOn (s:=cartesian a N)
  exact ((hc.sub continuousOn_const).pow _).div (hc.add continuousOn_const)
    (fun p hp => by dsimp; linarith only [strong (hp k)])

theorem continuous_grid (N : ℕ) :
    ContinuousOn (gridPair a s) (cartesian a N) := by
  have hp (k : Fin N) : ContinuousOn (fun p => partner (p k)) (cartesian a N) :=
    ((continuous_apply k).continuousOn.sub continuousOn_const).sub (continuous_rate k)
  exact (continuousOn_const.mul (continuousOn_finset_sum _ fun k _ => continuous_rate k)).prodMk
    (continuousOn_const.mul (continuousOn_finset_sum _ fun k _ => hp k))

theorem compact_image (N : ℕ) : IsCompact (imagePairs s N) :=
  (compact_grid a N).image_of_continuousOn (continuous_grid s N)

theorem train_image (N : ℕ) :
    v ∈ imagePairs s N ↔ ∃ T : Buried.Train a, T.points.length=N ∧ expected T s = v := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    let T : Buried.Train a :=
      { points := List.ofFn p
        valid := by
          intro x hx
          obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hx
          exact hp k }
    refine ⟨T,List.length_ofFn,?_⟩
    simp only [expected,Buried.testSum,T,List.map_ofFn,Function.comp_def,List.sum_ofFn,gridPair]
  rintro ⟨T,rfl,rfl⟩
  exact ⟨T.points.get,ok T,(to_grid T s).symm⟩

theorem image_order (hv : v ∈ imagePairs s N) : v ∈ Icc (lowPair a N s) (highPair a N s) := by
  obtain ⟨T,hT,rfl⟩ := (train_image s N).mp hv
  exact contains_train s T hT

end Kasumi.Interaction
#print axioms Kasumi.Interaction.compact_grid
#print axioms Kasumi.Interaction.continuous_rate
#print axioms Kasumi.Interaction.continuous_grid
#print axioms Kasumi.Interaction.compact_image
#print axioms Kasumi.Interaction.train_image
#print axioms Kasumi.Interaction.image_order
