import FanAuto

noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord
open EulerRay MovingPatch
open PhaseAffine (dot)
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (α r : ℝ) (hr : r^2=1)

include ht
theorem middle_scale : Recovered (middle h α r) t := scale_inner h ht

theorem inlet_scale : Recovered (inlet h α r) t :=
  scale_outer ht (density_pos (inlet h α r) t)

theorem buffer_scale (p : ℝ) : Recovered (buffer a p α r) t :=
  scale_outer ht (density_pos (buffer a p α r) t)

theorem outer_scale : Recovered (outerLayer r) t :=
  scale_outer ht (density_pos (outerLayer r) t)

omit ht
variable (D B z : ℝ)
variable (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

structure Smooth (w : Field) (t x : ℝ) : Prop where
  local_eq : Local w t x
  recovery : Recovered w t
  solves : Solves (g L hL) (frame (planar D)) (physical D B z w) t x
  friction : 0 < MovingPatch.drag (physical D B z w) t x
  heating : MovingPatch.drag (physical D B z w) t x=4*pressure w t*(2*w.base.ux t x+thin t)
  slip : ∀ i, 0 < PhaseDrag.heat (vel (value D B z w t x)) (autonomous (value D B z w t x)) i

theorem smooth (w : Field) {x : ℝ} (l : Local w t x) (e : Recovered w t) :
    Smooth D B z L hL w t x := by
  refine ⟨l,e,autonomous_derivatives D B z w t x L hL e l,actual_drag_strict D B z w t x e l,
    actual_rate D B z w t x e l,?_⟩
  intro i
  rw [recovers _ _ _ _ _ _ e,value,heat_share]
  exact div_pos (mul_pos (mul_pos (SlipShock.j_pos i) (dragK_pos w t x)) l.active) (by norm_num)

include ht hr
theorem core_solves (x : ℝ) (hx : 0 ≤ r*x) :
    Smooth D B z L hL (middle h α r) t x :=
  smooth D B z L hL _ (middle_local h ht α r hr x hx) (middle_scale h ht α r)

theorem inlet_solves (x : ℝ) :
    Smooth D B z L hL (inlet h α r) t x :=
  smooth D B z L hL _ (inlet_local h ht α r hr x) (inlet_scale h ht α r)

include h in
theorem buffer_solves (x : ℝ) :
    Smooth D B z L hL (buffer a p α r) t x :=
  smooth D B z L hL _ (buffer_local h ht α r hr x) (buffer_scale ht α r p)

theorem outer_solves (x : ℝ) :
    Smooth D B z L hL (outerLayer r) t x :=
  smooth D B z L hL _ (outer_local ht r hr x) (outer_scale ht r)

end Kasumi.Fan
#print axioms Kasumi.Fan.middle_scale
#print axioms Kasumi.Fan.inlet_scale
#print axioms Kasumi.Fan.buffer_scale
#print axioms Kasumi.Fan.outer_scale
#print axioms Kasumi.Fan.smooth
#print axioms Kasumi.Fan.core_solves
#print axioms Kasumi.Fan.inlet_solves
#print axioms Kasumi.Fan.buffer_solves
#print axioms Kasumi.Fan.outer_solves
