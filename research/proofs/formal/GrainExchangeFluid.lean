import GrainExchangeFaceGap

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

/-! Velocity on the fixed exterior normal faces is zero. The reaction
acting on the wall is recorded with the same sign as the fluid impulse. -/

variable {C F : Type*} [Fintype C] [Fintype F]
variable (a : Faces C F) (ρ : C → ℝ) (u : F → ℝ) (p : C → V)

def Closed := ∀ f, a.free f = false → u f = 0
def carrierK := ∑ f, faceMass a ρ f * (u f)^2
def faceNext (f : F) := if a.free f then u f - facePull a p f / faceMass a ρ f else u f
def wallPull (f : F) : V := if a.free f then 0 else -axisLift a (facePull a p) f
def wallTotal := ∑ f, wallPull a p f
def momentum (f : F) := (faceMass a ρ f * u f) • unit (a.dir f)
def fluidTotal := ∑ f, momentum a ρ u f
def fluidTorque (y : F → V) := ∑ f, cross (y f) (momentum a ρ u f)
def wallTorque (y : F → V) := ∑ f, cross (y f) (wallPull a p f)

theorem closed_next (h : Closed a u) : Closed a (faceNext a ρ u p) := by
  intro f hf
  simp [faceNext,hf,h f hf]

theorem face_update_momentum (hρ : ∀ i, 0 < ρ i) (f : F) :
    momentum a ρ (faceNext a ρ u p) f + wallPull a p f =
      momentum a ρ u f - axisLift a (facePull a p) f := by
  unfold momentum axisLift faceNext wallPull
  cases h : a.free f
  · simp [sub_eq_add_neg,axisLift]
  · simp only [if_true,add_zero,mul_sub,mul_div_cancel₀ _ (face_positive a ρ hρ f).ne',sub_smul]

theorem fluid_linear (hρ : ∀ i, 0 < ρ i) :
    fluidTotal a ρ (faceNext a ρ u p) + wallTotal a p =
      fluidTotal a ρ u - ∑ i, p i := by
  rw [fluidTotal,wallTotal,← sum_add_distrib]
  simp only [face_update_momentum a ρ u p hρ,sum_sub_distrib,face_linear,fluidTotal]

theorem fluid_angular (hρ : ∀ i, 0 < ρ i) (x : C → V) (y : F → V)
    (h : FaceAligned a x y) :
    fluidTorque a ρ (faceNext a ρ u p) y + wallTorque a p y =
      fluidTorque a ρ u y - ∑ i, cross (x i) (p i) := by
  have hsub (x v w : V) : cross x (v-w) = cross x v - cross x w := by
    rw [eq_sub_iff_add_eq,← cross_ra,sub_add_cancel]
  rw [fluidTorque,wallTorque,← sum_add_distrib]
  simp only [← cross_ra,face_update_momentum a ρ u p hρ,hsub,sum_sub_distrib,
    face_angular a x y h,fluidTorque]

theorem face_update_cost (hρ : ∀ i, 0 < ρ i) (hc : Closed a u) (f : F) :
    faceMass a ρ f * (u f)^2 - faceMass a ρ f * (faceNext a ρ u p f)^2 =
      2 * (u f * facePull a p f) - freeCost a ρ p f := by
  have hf := face_positive a ρ hρ f
  cases h : a.free f
  · simp [faceNext,freeCost,h,hc f h]
  · simp only [faceNext,freeCost,allCost,h,if_true]
    field_simp
    ring

theorem carrier_work (hρ : ∀ i, 0 < ρ i) (hc : Closed a u) :
    carrierK a ρ u - carrierK a ρ (faceNext a ρ u p) =
      2*(∑ i, dot (cellVelocity a u i) (p i)) - ∑ f, freeCost a ρ p f := by
  rw [carrierK,carrierK,← sum_sub_distrib]
  simp only [face_update_cost a ρ u p hρ hc,sum_sub_distrib,← mul_sum,face_work]

theorem carrier_loss (hρ : ∀ i, 0 < ρ i) (hc : Closed a u) :
    carrierK a ρ u - carrierK a ρ (faceNext a ρ u p) =
      2*(∑ i, dot (cellVelocity a u i) (p i)) - (∑ i, cost (ρ i) (p i)) + faceGap a ρ p := by
  rw [carrier_work a ρ u p hρ hc,face_decomposition a ρ p hρ]
  ring

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.closed_next
#print axioms Kasumi.GrainExchange.face_update_momentum
#print axioms Kasumi.GrainExchange.fluid_linear
#print axioms Kasumi.GrainExchange.fluid_angular
#print axioms Kasumi.GrainExchange.face_update_cost
#print axioms Kasumi.GrainExchange.carrier_work
#print axioms Kasumi.GrainExchange.carrier_loss
