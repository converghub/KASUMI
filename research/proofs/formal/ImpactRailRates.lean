import ImpactRailSystem

/-! Pointwise expressions for all three volume rates. At fixed
transverse coordinate even the time-dependent rates acquire exactly
the density compression factor on crossing the front. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Crossing (Profile Params Side up down)
open Curved (shock)

variable (r : Rig) (f : Profile) (b i j : Bool) (x : X)

theorem layer_drag :
    Coupled.drag (layers r b j) x = 2 * density r j * drift r.d (x 0)^2 := by
  simp only [Coupled.drag,layers,Fintype.sum_bool,drag,phase_density]
  ring

theorem layer_loss (l : Bool) :
    Coupled.loss (layers r b j) l x =
      if b = l then 2 * density r j * visc r.d b x * rate r.d x^2 else 0 := by
  have ht (n : Bool) : ((layers r b j).phase n).solid = b := rfl
  have hf (n : Bool) : viscosity ((layers r b j).phase n) x =
      density r j * visc r.d b x * rate r.d x ^ 2 := by
    rw [←phase_density r b]
    exact loss _ _ _ _ _ _ _
  simp only [Coupled.loss,Fintype.sum_bool,ht,hf]
  split <;> ring

theorem layer_work : Coupled.compression (layers r b j) x = 0 := by
  apply Finset.sum_eq_zero
  exact fun n _ => zero_work r.d (phase r b j) (speed r j) (stretchJ r j) b n x

theorem air_rates : Coupled.drag (air r j f) x = 0 ∧
    (∀ b, Coupled.loss (air r j f) b x = 0) ∧ Coupled.compression (air r j f) x = 0 := by
  simp [Coupled.drag,Coupled.loss,Coupled.compression,air,Film.mirror,PhaseDrag.heat,
    Crossing.zero_work,Crossing.zero_loss]

theorem heating_jump (l : Bool) :
    Coupled.drag (layers r b true) x = r.o.r * Coupled.drag (layers r b false) x ∧
    Coupled.loss (layers r b true) l x = r.o.r * Coupled.loss (layers r b false) l x := by
  rw [layer_drag,layer_drag,layer_loss,layer_loss]
  simp [density]
  split <;> constructor <;> ring

theorem drag_pos :
    0 < Coupled.drag (layers r b j) x := by
  rw [layer_drag]
  exact mul_pos (mul_pos (by norm_num) (density_pos r j)) (sq_pos_of_pos (drift_pos _ _))

theorem loss_pos (hx : x ∈ domain r.d) (hy : 0 < x 2) :
    0 < Coupled.loss (layers r b j) b x := by
  rw [layer_loss,if_pos rfl]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (density_pos r j)) (visc_pos _ b x hx))
    (sq_pos_of_pos (mul_pos r.d.shear hy))

theorem drag_nice : Every (fun m => Nice (Coupled.drag m)) (mesh r f) := by
  refine regions r f (fun l => ?_) (fun m l => ?_)
  · rw [show Coupled.drag (air r l f) = 0 from funext fun z => (air_rates r f l z).1]
    exact nice continuous_const
  apply nice
  simp only [show Coupled.drag (layers r m l) = _ from funext (layer_drag r m l),drift]
  fun_prop

theorem loss_nice (l : Bool) : Every (fun m => Nice (Coupled.loss m l)) (mesh r f) := by
  refine regions r f (fun n => ?_) (fun m n => ?_)
  · rw [show Coupled.loss (air r n f) l = 0 from funext fun z => (air_rates r f n z).2.1 l]
    exact nice continuous_const
  apply nice
  rw [show Coupled.loss (layers r m n) l = _ from funext fun z => layer_loss r m n z l]
  by_cases h : m = l <;> simp only [h,if_true,if_false,visc,rate] <;> fun_prop

theorem work_nice : Every (fun m => Nice (Coupled.compression m)) (mesh r f) := by
  refine regions r f (fun n => ?_) (fun m n => ?_)
  · rw [show Coupled.compression (air r n f) = 0 from funext fun z => (air_rates r f n z).2.2]
    exact nice continuous_const
  rw [show Coupled.compression (layers r m n) = 0 from funext fun z => layer_work r m n z]
  exact nice continuous_const

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.layer_drag
#print axioms Kasumi.Impact.Atlas.Rail.layer_loss
#print axioms Kasumi.Impact.Atlas.Rail.layer_work
#print axioms Kasumi.Impact.Atlas.Rail.air_rates
#print axioms Kasumi.Impact.Atlas.Rail.heating_jump
#print axioms Kasumi.Impact.Atlas.Rail.drag_pos
#print axioms Kasumi.Impact.Atlas.Rail.loss_pos
#print axioms Kasumi.Impact.Atlas.Rail.drag_nice
#print axioms Kasumi.Impact.Atlas.Rail.loss_nice
#print axioms Kasumi.Impact.Atlas.Rail.work_nice
