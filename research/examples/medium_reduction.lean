import medium_modes
import medium_emission

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

def oscillator (M A B : ℝ) (g : ℝ≥0) (y : State ℝ) : State ℝ :=
  let q := y.1
  let v := y.2.1
  let c := 1 + (g:ℝ) * max (heat y.2.2) 0
  (v, (Reaction.push (-v) - c * (30*v) - (A*q + B*q^3)) / M,
    fun i => c * (v*((i.val:ℝ)+1))^2,
    Reaction.heat (-v), Sweep.reversible (-v), Sweep.supply 0 v)

variable (b : Body) (g : ℝ≥0)

def lakeSystem := driven b profile profile_smooth g

theorem applied_scalar (v : ℝ) (z : Book) :
    applied (lakeSystem b g) v z =
    Reaction.push (-v) - (1 + (g:ℝ) * max (heat z) 0) * (30*v) := by
  simp [applied,lakeSystem,driven,Port.load,Port.drag,sensor,Fin.sum_univ_four,factor,
    (show (3:Fin 4).val = 3 by decide)]
  left
  ring

theorem changes_scalar (v : ℝ) (z : Book) :
    changes (lakeSystem b g) v z =
      (fun i => (1 + (g:ℝ) * max (heat z) 0) * (v*((i.val:ℝ)+1))^2,
        Reaction.heat (-v), Sweep.reversible (-v), Sweep.supply 0 v) := by
  simp [changes,lakeSystem,driven,Port.loss,Port.shock,Port.rev,Port.input,sensor,factor]

theorem reduced (y : State ℝ) :
    field (lakeSystem b g) y = oscillator (momentM b) (momentA b) (momentB b) g y := by
  have hv : y ∈ valid (lakeSystem b g) := shear_valid _ (mode_simple y.1) b.region
  have hm := (acceleration_iff (lakeSystem b g) y hv _).mpr rfl 1
  rw [applied_scalar] at hm
  change bilinear (baseline (shearKernel profile profile_smooth) b) _ 1 +
    work (shearKernel profile profile_smooth) b y.1 1 = _ at hm
  rw [baseline_form,mode_mass,mode_work] at hm
  simp only [RCLike.inner_apply,star_trivial,mul_one,one_mul] at hm
  simp only [field,changes_scalar,oscillator,Prod.mk.injEq,true_and,and_true]
  exact (eq_div_iff (momentM_pos b).ne').mpr (eq_sub_of_add_eq hm)

theorem reduced_law {x : ℝ → State ℝ} {t : ℝ} (hx : Weak (lakeSystem b g) 1 0 t x) :
    ∀ s ∈ Icc 0 t, HasDerivAt x (oscillator (momentM b) (momentA b) (momentB b) g (x s)) s := by
  intro s hs
  rw [← reduced]
  exact (((weak_iff.mp hx).2 s hs).2)

theorem reduced_energy (q v : ℝ) (z : Book) :
    energy (lakeSystem b g) (q,v,z) =
      momentM b * v^2 / 2 + stored (shearKernel profile profile_smooth) b 0 +
      momentA b * q^2 / 2 + momentB b * q^4 / 4 := by
  let L := shearKernel profile profile_smooth
  have hq (r : ℝ) : r ∈ Good L b.region := shear_valid L (mode_simple r) _
  let P (r : ℝ) := stored L b r - (momentA b*r^2/2 + momentB b*r^4/4)
  have hd (r : ℝ) : HasDerivAt P 0 r := by
    have hs := stored_rate L b (q:=fun s => s) (v:=fun _ => 1) (t:=r)
      (Eventually.of_forall fun s => ⟨hq s,hasDerivAt_id' s,continuousAt_const⟩)
    rw [stress_work L b (hq r),mode_work] at hs
    refine (hs.sub ((((hasDerivAt_pow 2 r).const_mul (momentA b)).div_const 2).add
      (((hasDerivAt_pow 4 r).const_mul (momentB b)).div_const 4))).congr_deriv ?_
    norm_num
    ring
  have hp := is_const_of_deriv_eq_zero (f:=P) (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) q 0
  simp [P] at hp
  have ha : massForm L b v v = momentM b * v^2 := by
    have hw := mode_mass b v
    change massForm L b v 1 = _ at hw
    rw [← massOp_apply] at hw ⊢
    calc
      _ = massOp L b v (v • (1:ℝ)) := by rw [smul_eq_mul,mul_one]
      _ = _ := by rw [map_smul,hw,smul_eq_mul]; ring
  change bilinear (baseline L b) v v / 2 + stored L b q =
    momentM b * v^2 / 2 + stored L b 0 + _ + _
  rw [baseline_form,ha]
  linarith only [hp]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.applied_scalar
#print axioms Kasumi.FreeBoundary.Medium.changes_scalar
#print axioms Kasumi.FreeBoundary.Medium.reduced
#print axioms Kasumi.FreeBoundary.Medium.reduced_law
#print axioms Kasumi.FreeBoundary.Medium.reduced_energy
