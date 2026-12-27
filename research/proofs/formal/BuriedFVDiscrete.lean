import BuriedFVEndpoint
import BuriedFVBackward
import BuriedFVPredict

/-! Both discrete endpoints are characterized by the Cartesian face equations. The backward equation is uniquely solvable on the row for every nonnegative time step. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

variable {h : ℝ} {Q R : Row}

theorem frozen_unique {F : Row} (hu : FVStep D L hL h Q R Q) (hv : FVStep D L hL h Q F Q) :
    R=F := by
  funext y
  have hs := local_step D y L hL hu
  have ht := local_step D y L hL hv
  refine conserved_recovery L hL (fun i => (hs.mass i).trans (ht.mass i).symm) ?_ ?_
  · intro i k
    exact sub_left_inj.mp ((hs.mom i k).trans (ht.mom i k).symm)
  intro i
  exact sub_left_inj.mp ((hs.energy i).trans (ht.energy i).symm)

theorem implicit_equivalence (hh : 0 ≤ h) (w : Box a z d) :
    FVStep D L hL h (row a D α z d) R R ↔ R=backward a D α z d h := by
  have hs := backward_step D α L hL hh w
  refine ⟨fun hr => ?_,fun hu => hu.symm ▸ hs⟩
  funext B
  exact backward_unique_local D B α L hL hh w
    (local_step D B L hL hr) (local_step D B L hL hs)

theorem explicit_equivalence (hh : Safe a h) (w : Box a z d) :
    FVStep D L hL h (row a D α z d) R (row a D α z d) ↔ R=predict a D α z d h := by
  have hs := predictor_step D α L hL hh w
  exact ⟨fun hr => frozen_unique D L hL hr hs,fun hu => hu.symm ▸ hs⟩

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.frozen_unique
#print axioms Kasumi.BuriedFV.implicit_equivalence
#print axioms Kasumi.BuriedFV.explicit_equivalence
