import GrainExchangeLedger

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! Include the fixed wall in impulse balance. At the edge of the box,
clamping the trilinear support need not reproduce the support position.
The displaced angular impulse is then explicitly measurable. -/

def totalLinear := fluidTotal a.grid a.cell u + particleTotal a.body z
def totalAngular (b : B → V) (y : F → V) :=
  fluidTorque a.grid a.cell u y + particleTorque a.body z b

def linearDrift (J : Point B → V) (p : C → V) :=
  totalLinear a (faceNext a.grid a.cell u p) (grainNext a.body z J) +
  wallTotal a.grid p - totalLinear a u z
def angularDrift (b : B → V) (y : F → V) (J : Point B → V) (p : C → V) :=
  totalAngular a (faceNext a.grid a.cell u p) (grainNext a.body z J) b y +
  wallTorque a.grid p y - totalAngular a u z b y

def GatherExact (b : B → V) (x : C → V) :=
  ∀ q, gather a.map x q = site a.body b q

variable (J : Point B → V) (p : C → V)

theorem linear_drift :
    linearDrift a u z J p = (∑ q, J q) - ∑ i, p i := by
  rw [linearDrift,totalLinear,totalLinear,add_right_comm,
    fluid_linear _ _ _ _ a.pos,population_linear]
  abel

theorem linear_conserved : linearDrift a u z J (spread a.map J) = 0 := by
  rw [linear_drift,transfer_linear,sub_self]

theorem angular_drift (b : B → V) (x : C → V) (y : F → V)
    (hg : FaceAligned a.grid x y) :
    angularDrift a u z b y J p =
      (∑ q, cross (site a.body b q) (J q)) - ∑ i, cross (x i) (p i) := by
  rw [angularDrift,totalAngular,totalAngular,add_right_comm,
    fluid_angular _ _ _ _ a.pos x y hg,population_angular]
  abel

theorem angular_error (b : B → V) (x : C → V) (y : F → V)
    (hg : FaceAligned a.grid x y) :
    angularDrift a u z b y J (spread a.map J) =
    ∑ q, cross (site a.body b q - gather a.map x q) (J q) := by
  rw [angular_drift _ _ _ _ _ _ x _ hg,transfer_angular,← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  rw [sub_eq_iff_eq_add,← cross_la,sub_add_cancel]

theorem angular_conserved (b : B → V) (x : C → V) (y : F → V)
    (hg : FaceAligned a.grid x y) (hw : GatherExact a b x) :
    angularDrift a u z b y J (spread a.map J) = 0 := by
  rw [angular_drift _ _ _ _ _ _ x _ hg,transfer_angular]
  simp only [hw _,sub_self]

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.linear_drift
#print axioms Kasumi.GrainExchange.linear_conserved
#print axioms Kasumi.GrainExchange.angular_drift
#print axioms Kasumi.GrainExchange.angular_error
#print axioms Kasumi.GrainExchange.angular_conserved
