import GrainExchangeSharp
import GrainExchangeWindow

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! Saturating translation modes. The overestimated load may be tuned to
any preconditioned response in (0,1]. -/

variable {k : ℝ} (hf : ∀ f, a.grid.free f = true) (hr : uniformRatio a k)

omit [Fintype B] in
theorem constant_kick (v : V) : bodyKick a (together a v) = fun _ => translation v := by
  funext b
  rw [body_kick,together_packet,response_translation]

include hf hr

theorem plug_decrement (v : V) : faceKick a (together a v) = stream a (k • v) := by
  funext f
  rw [face_kick,if_pos (hf f),div_eq_iff (face_positive a.grid a.cell a.pos f).ne']
  rw [facePull,faceMass,mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [together_spread a v i,hr i]
  change a.grid.share i f * ((k*a.cell i)*v (a.grid.dir f)) =
    k*v (a.grid.dir f) * (a.grid.share i f * a.cell i)
  ring

theorem plug_gram (v : V) : gram a (together a v) = fun _ => (1+k) • v := by
  have hc : cellVelocity a.grid (stream a (k • v)) = fun _ => k • v :=
    funext fun i => constant_faces a.grid i _
  funext q
  rw [gram_action,removed,Pi.add_apply,constant_kick,plug_decrement a hf hr,hc,
    gather_constant,siteVelocity,rigid_translation,add_smul,one_smul]

theorem plug_eigen (v : V) (e : ℝ) :
    act a (fun _ => (1+k)/e) (together a v) = e • together a v := by
  rw [act,LinearMap.comp_apply,plug_gram a hf hr]
  funext q
  have hk : 0 < 1+k := (plug_factor a hr q) ▸ factor_pos a q
  change (((1+k)/e)/nodeMass a.body q)⁻¹ • ((1+k) • v) = e • (nodeMass a.body q • v)
  rw [inv_div,div_eq_mul_inv,inv_div,smul_smul,smul_smul]
  congr 1
  field_simp
  ring

theorem plug_solution (v : V) (e t : ℝ) (he : 0 < e) :
    let d := fun _ : Point B => (1+k)/e
    let u := stream a (((e+t)*((1+k)/e)) • v)
    dragLaw a u 0 d t (together a v) := by
  dsimp only
  rw [dragLaw,implicit_eval,plug_eigen a hf hr,← add_smul,drive_unit,trial]
  funext q
  have h : 0 < 1+k := (plug_factor a hr q) ▸ factor_pos a q
  have hp := div_pos h he
  rw [Pi.smul_apply,scaled,plug_slip,together,smul_smul,smul_smul]
  congr 1
  field_simp
  ring

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.constant_kick
#print axioms Kasumi.GrainExchange.plug_decrement
#print axioms Kasumi.GrainExchange.plug_gram
#print axioms Kasumi.GrainExchange.plug_eigen
#print axioms Kasumi.GrainExchange.plug_solution
