import ImpactDiffuseFront

/-!
Retarded times for the two transverse elastic characteristics. A signal is indexed by its time
of crossing the shock. Both characteristics enter the shock upstream and leave it downstream.
All signals are C¹, with no amplitude bound.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

structure Signal where
  value : ℝ → ℝ
  regular : ContDiff ℝ 1 value

structure Waves where
  plus : Signal
  minus : Signal

variable (D : Regime) (j : Bool) (l : ℝ) (f : Signal) (x : X)

def OnPlane (x : X) := x 1 = D.speed*x 0
def fast := D.m + D.c
def slow := D.m - D.c

theorem on_face (y : Vec) : OnPlane D (face (Curved.shock D.speed) y) := by
  rw [Curved.shock_face]
  rfl

theorem fast_pos : 0 < fast D := add_pos D.m_pos D.c_pos

theorem slow_pos : 0 < slow D := by
  rw [slow,D.mass]
  nlinarith only [D.c_pos,mul_pos D.c_pos (sub_pos.mpr D.compressive)]

theorem gap : fast D * slow D = D.m^2-D.k := by
  unfold fast slow Regime.k
  ring

def propagation := D.speed + stretchX D j*l

theorem overtakes (hl : 0 < l) : D.speed < propagation D j l :=
  lt_add_of_pos_right _ (mul_pos (stretch_pos D j) hl)

def phase (x : X) := x 0 - (x 1-D.speed*x 0)/(stretchX D j*l)
def signal (x : X) := f.value (phase D j l x)

theorem phase_trace (hx : OnPlane D x) : phase D j l x = x 0 := by
  rw [phase,hx,sub_self,zero_div,sub_zero]

theorem phase_regular : ContDiff ℝ 1 (phase D j l) := by
  have ht := contDiff_apply ℝ ℝ (0:Slot) (n := 1)
  exact ht.sub (((contDiff_apply ℝ ℝ (1:Slot)).sub (contDiff_const.mul ht)).div_const _)

theorem regular : ContDiff ℝ 1 (signal D j l f) := f.regular.comp (phase_regular D j l)

theorem signal_dx (i : Slot) :
    dx i (signal D j l f) x =
      deriv f.value (phase D j l x) * (basis i 0 - (basis i 1 - D.speed*basis i 0)/(stretchX D j*l)) := by
  have ht := Curved.ray_deriv x i 0
  have hu := ht.sub (((Curved.ray_deriv x i 1).sub (ht.const_mul D.speed)).div_const (stretchX D j*l))
  have hd := along ((regular D j l f).differentiable le_rfl x) i
  rw [hd.unique ((f.regular.differentiable le_rfl _).hasDerivAt.comp 0 hu),ray_zero]

theorem signal_space :
    dx 1 (signal D j l f) x = -(deriv f.value (phase D j l x)/(stretchX D j*l)) := by
  simp +decide [signal_dx,basis,Pi.single_apply,div_eq_mul_inv,mul_assoc]

theorem signal_transport (hl : 0 < l) :
    dx 0 (signal D j l f) x + propagation D j l*dx 1 (signal D j l f) x = 0 := by
  have hv := (stretch_pos D j).ne'
  simp +decide [signal_dx,basis,Pi.single_apply,propagation]
  field_simp
  ring

theorem signal_flat (i : Slot) (hi : i ≠ 0) (hj : i ≠ 1) : dx i (signal D j l f) x = 0 := by
  simp [signal_dx,basis,Pi.single_apply,hi,hj,Ne.symm hi,Ne.symm hj]

theorem signal_constant (i : Slot) (hi : i ≠ 0) (hj : i ≠ 1) (a : ℝ) :
    signal D j l f (ray i x a) = signal D j l f x := by
  simp [signal,phase,ray,basis,Pi.single_apply,hi,hj,Ne.symm hi,Ne.symm hj]

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.on_face
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.fast_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.slow_pos
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.gap
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.overtakes
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.phase_trace
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.phase_regular
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.regular
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.signal_dx
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.signal_space
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.signal_transport
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.signal_flat
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.signal_constant
