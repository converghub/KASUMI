import GrainExchangeDilation
import GrainExchangeBilinear

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! Matrix-free action. The fluid component here is the decrement, so
the solid and carrier contributions enter the slip removal with the same
sign. All clamped faces have zero decrement. -/

theorem response_add (g : Grain) (j k : Slot → V) :
    response g (j+k) = response g j + response g k := by
  symm
  apply (response_unique _ _ _).mp
  have h (x y : Motion) : gauge g (x+y) = gauge g x + gauge g y := by
    simp [gauge,smul_add,inertia_add]
  rw [h,response_solves,response_solves]
  simp [resultant,cross_ra,sum_add_distrib]

def bodyKick : Impulses B →ₗ[ℝ] (B → Motion) where
  toFun J b := response (a.body b) (collect J b)
  map_add' J K := by
    funext b
    exact response_add (a.body b) (collect J b) (collect K b)
  map_smul' t J := by
    funext b
    exact response_smul (a.body b) (collect J b) t

def cellKick : Impulses B →ₗ[ℝ] (C → V) where
  toFun J := spread a.map J
  map_add' J K := by
    funext i
    simp only [spread,Pi.add_apply,smul_add,sum_add_distrib]
  map_smul' t J := spread_smul a J t

def faceKick : Impulses B →ₗ[ℝ] (F → ℝ) where
  toFun J f := if a.grid.free f then
    facePull a.grid (cellKick a J) f / faceMass a.grid a.cell f else 0
  map_add' J K := by
    funext f
    simp only [map_add,Pi.add_apply,facePull,mul_add,sum_add_distrib,add_div]
    split <;> simp
  map_smul' t J := by
    funext f
    simp only [map_smul,pull_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split <;> ring

variable (J K : Impulses B)
omit [Fintype B] in
theorem body_kick (b : B) : bodyKick a J b = response (a.body b) (collect J b) := rfl
theorem cell_kick : cellKick a J = spread a.map J := rfl
theorem face_kick (f : F) : faceKick a J f = if a.grid.free f then
    facePull a.grid (spread a.map J) f / faceMass a.grid a.cell f else 0 := rfl

omit [Fintype B] in
theorem post_body : grainNext a.body z J = z + bodyKick a J := rfl
theorem post_faces :
    faceNext a.grid a.cell u (spread a.map J) = u - faceKick a J := by
  funext f
  rw [Pi.sub_apply,face_kick,faceNext]
  split <;> simp

def removed := siteVelocity a.body (bodyKick a J) +
  gather a.map (cellVelocity a.grid (faceKick a J))

theorem final_slip :
    misfit a (faceNext a.grid a.cell u (spread a.map J)) (grainNext a.body z J) =
      misfit a u z - removed a J := by
  funext q
  rw [post_body,post_faces]
  simp only [misfit,removed,cellVelocity,Pi.sub_apply,mul_sub,sub_smul,sum_sub_distrib,
    gather,smul_sub,siteVelocity,Pi.add_apply,rigid_add]
  abel

theorem metric_comm (g : Grain) (x y : Motion) : metric g x y = metric g y x := by
  rw [← six_metric,← six_metric]
  exact sum_congr rfl fun _ _ => by rw [comm]

theorem body_kick_work :
    pair (siteVelocity a.body (bodyKick a J)) K =
      ∑ b, metric (a.body b) (bodyKick a J b) (bodyKick a K b) := by
  rw [pair_eval,Fintype.sum_prod_type]
  exact sum_congr rfl fun b _ => (response_work _ (collect K b) _).symm

theorem face_kick_work :
    pair (gather a.map (cellVelocity a.grid (faceKick a J))) K =
      ∑ f, faceKick a J f * facePull a.grid (spread a.map K) f := by
  rw [pair_eval,← transfer_work,face_work]

theorem removed_work :
    pair (removed a J) K =
      (∑ b, metric (a.body b) (bodyKick a J b) (bodyKick a K b)) +
        ∑ f, faceKick a J f * facePull a.grid (spread a.map K) f := by
  rw [removed,map_add,LinearMap.add_apply,body_kick_work,face_kick_work]

theorem removed_symmetric : pair (removed a J) K = pair (removed a K) J := by
  rw [removed_work,removed_work]
  congr 1
  · exact sum_congr rfl fun _ _ => metric_comm _ _ _
  · refine sum_congr rfl ?_
    intro f _
    rw [face_kick,face_kick]
    split <;> ring

theorem removed_energy :
    pair (removed a J) J = exchangeCost a J (spread a.map J) := by
  rw [removed_work,exchangeCost,rigidCost,fluidCost]
  congr 1
  refine sum_congr rfl ?_
  intro f _
  rw [face_kick,freeCost,allCost]
  split <;> ring

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.response_add
#print axioms Kasumi.GrainExchange.body_kick
#print axioms Kasumi.GrainExchange.cell_kick
#print axioms Kasumi.GrainExchange.face_kick
#print axioms Kasumi.GrainExchange.post_body
#print axioms Kasumi.GrainExchange.post_faces
#print axioms Kasumi.GrainExchange.final_slip
#print axioms Kasumi.GrainExchange.metric_comm
#print axioms Kasumi.GrainExchange.body_kick_work
#print axioms Kasumi.GrainExchange.face_kick_work
#print axioms Kasumi.GrainExchange.removed_work
#print axioms Kasumi.GrainExchange.removed_symmetric
#print axioms Kasumi.GrainExchange.removed_energy
