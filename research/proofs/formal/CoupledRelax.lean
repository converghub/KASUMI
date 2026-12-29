import CoupledBulk
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! An exact homogeneous two-phase relaxation. The density of each
phase is one. Each loses kinetic energy and warms, at fixed total
energy per phase. Only volume drag contributes to the heat rate.
Thermodynamic positivity is asserted on the forward half-space. -/
noncomputable section
namespace Kasumi.Coupled.Relax
open Finset Filter

def direction (b : Bool) (i : Axis) : ℝ :=
  if i = 0 then (if b then 1 else -1) else 0

def temperature (x : X) := 1 - Real.exp (-2 * x 0) / 2

def body (b : Bool) : Body where
  ρ := fun _ => 1
  e := temperature
  θ := temperature
  p := temperature
  v := fun x i => direction b i * Real.exp (-(x 0))
  q := fun _ _ => 0
  F := fun _ => eye
  W := fun _ => 0
  P := fun _ _ _ => 0
  μ := fun _ => 0
  ζ := fun _ => 0
  solid := false

def pair : Mixture Bool where
  phase := body
  resistance := fun _ _ _ => 1/2
  exchange := fun _ _ _ => 1

theorem positive (b : Bool) (z : X) (ht : 0 ≤ z 0) : 0 < (pair.phase b).θ z := by
  change 0 < 1 - Real.exp (-2 * z 0) / 2
  have he : Real.exp (-2 * z 0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

theorem stress_eq (b : Bool) (z : X) (i j : Axis) :
    stress (body b) z i j = if i = j then -temperature z else 0 := by
  simp [stress,body,elastic]

theorem smooth (b : Bool) (z : X) : Regular (body b) z := by
  have hv (i : Axis) : DifferentiableAt ℝ (fun x => (body b).v x i) z := by
    simp only [body]
    fun_prop
  have he : DifferentiableAt ℝ temperature z := by unfold temperature; fun_prop
  have hm (k : Slot) : DifferentiableAt ℝ (mass (body b) k) z := by
    induction k using Fin.cases with
    | zero => exact differentiableAt_const (1 * 1 : ℝ)
    | succ j => exact (hv j).const_mul 1
  have hp (i : Axis) (k : Slot) : DifferentiableAt ℝ (momentum (body b) i k) z := by
    refine ((hm k).mul (hv i)).sub ?_
    induction k using Fin.cases with
    | zero => exact differentiableAt_const (0 : ℝ)
    | succ j =>
      change DifferentiableAt ℝ (fun x => stress (body b) x i j) z
      by_cases h : i = j
      · simp only [stress_eq,h,if_true]
        exact he.neg
      · simp only [stress_eq,h,if_false]
        exact differentiableAt_const _
  have hu (k : Slot) : DifferentiableAt ℝ (thermal (body b) k) z := by
    refine ((hm k).mul he).add ?_
    induction k using Fin.cases with
    | zero => exact differentiableAt_const (0 : ℝ)
    | succ _ => exact differentiableAt_const (0 : ℝ)
  refine ⟨potential_zero,hv,fun i j => differentiableAt_const (eye i j),hm,hp,hu,?_⟩
  have hk : DifferentiableAt ℝ (kinetic (body b)) z := by
    unfold kinetic
    simp only [div_eq_mul_inv]
    apply DifferentiableAt.mul_const
    exact DifferentiableAt.sum fun i _ => (hv i).pow 2
  exact fun k => ((hu k).add ((hm k).mul ((differentiableAt_const _).sub hk))).add
    (DifferentiableAt.sum fun i _ => (hp i k).mul (hv i))

theorem spatial {g : Scalar} {z : X} (hg : DifferentiableAt ℝ g z)
    (const : ∀ x : X, x 0 = z 0 → g x = g z) (j : Axis) : dx j.succ g z = 0 := by
  have h (s : ℝ) : g (ray j.succ z s) = g z :=
    const _ (by simp [ray,basis,Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm])
  have r := along hg j.succ
  simp_rw [h] at r
  exact r.unique (hasDerivAt_const _ _)

theorem homogeneous {C : Current} {z : X} (hc : ∀ k, DifferentiableAt ℝ (C k) z)
    (const : ∀ j : Axis, ∀ x : X, x 0 = z 0 → C j.succ x = C j.succ z) :
    divergence C z = dx 0 (C 0) z := by
  unfold divergence
  rw [Fin.sum_univ_succ, sum_eq_zero (fun j _ => spatial (hc j.succ) (const j) j),add_zero]

theorem gradient (b : Bool) (z : X) : grad (body b) z = 0 := by
  funext i j
  exact spatial ((smooth b z).velocity i) (fun x hx => by simp only [body,hx]) j

theorem continuity (b : Bool) (z : X) : divergence (mass (body b)) z = 0 := by
  rw [homogeneous (smooth b z).m (fun j x hx => by simp only [mass,Fin.cases_succ,body,hx])]
  change dx 0 (fun _ => 1 * 1) z = 0
  simp [dx]

theorem resistance_eq (b : Bool) (z : X) (i : Axis) :
    resistance pair z b i = (body b).v z i := by
  cases b <;> simp [resistance,pair,PhaseDrag.force,PhaseDrag.lap,velocities,
    Fintype.sum_bool,body,direction] <;> split <;> ring

theorem impulse (b : Bool) (z : X) (i : Axis) :
    divergence (momentum (body b) i) z = -resistance pair z b i := by
  rw [homogeneous ((smooth b z).p i) (fun j x hx => by
    simp only [momentum,mass,traction,Fin.cases_succ,stress_eq]
    simp only [body,temperature,hx]), resistance_eq]
  apply (along ((smooth b z).p i 0) 0).unique
  have h := (((hasDerivAt_id' (0 : ℝ)).const_add (z 0)).neg.exp).const_mul (direction b i)
  simpa [momentum,mass,traction,body,ray,basis] using h

theorem exp_square (t : ℝ) : Real.exp (-2 * t) = Real.exp (-t)^2 := by
  rw [show -2 * t = -t + -t by ring,Real.exp_add,pow_two]

theorem stored (b : Bool) (z : X) : total (body b) 0 z = 1 := by
  rw [total_formula]
  cases b <;> simp +decide [thermal,mass,traction,kinetic,body,direction,temperature,
    Fin.sum_univ_three,exp_square,-neg_mul,neg_one_mul]

theorem source (b : Bool) (z : X) : energySource pair z b = 0 := by
  cases b <;> simp +decide [energySource,pair,PhaseDrag.lap,PhaseDrag.sq,velocities,
    Fintype.sum_bool,Fin.sum_univ_three,body,direction]

theorem energy (b : Bool) (z : X) :
    divergence (total (body b)) z = energySource pair z b := by
  rw [source,homogeneous (smooth b z).e (fun j x hx => by
    simp only [total,momentum,mass,traction,thermal,kinetic,Fin.cases_succ,stress_eq]
    simp only [body,temperature,hx])]
  have h : total (body b) 0 = fun _ => 1 := funext (stored b)
  simp [h,dx]

theorem solution (z : X) : System pair z := by
  refine ⟨⟨fun _ _ => rfl,fun _ _ => by norm_num [pair]⟩,
    ⟨fun _ _ => rfl,fun _ _ => by norm_num [pair]⟩,fun b =>
      ⟨smooth b z,one_pos,le_rfl,le_rfl,continuity b z,impulse b z,energy b z,?_⟩⟩
  intro i a
  change advect (body b) z i a = (body b).ρ z * stretch (grad (body b) z) ((body b).F z) i a
  rw [gradient]
  simp [advect,dF,dx,body,stretch]

theorem heat (z : X) : drag pair z = 2 * Real.exp (-2 * z 0) := by
  simp +decide [drag,pair,PhaseDrag.heat,PhaseDrag.dist2,Fintype.sum_bool,
    velocities,Fin.sum_univ_three,body,direction,exp_square,-neg_mul]
  ring

theorem heat_pos (z : X) : 0 < drag pair z := by
  rw [heat]
  exact mul_pos (by norm_num) (Real.exp_pos _)

theorem work (z : X) : compression pair z = 0 := by
  simp [compression,pair,reversible,gradient,trace]

theorem visc (b : Bool) (z : X) : loss pair b z = 0 := by
  simp [loss,pair,viscosity,diss,body]

/-- Cumulative drag heat per unit volume on a fixed spatial fibre. -/
def cumulative (z : X) (T : ℝ) :=
  ∫ t in (0 : ℝ)..T, drag pair (Function.update z 0 t)

theorem integrated (z : X) (T : ℝ) : cumulative z T = 1 - Real.exp (-2 * T) := by
  unfold cumulative
  simp only [heat,Function.update_self]
  have h (t : ℝ) : HasDerivAt (fun u : ℝ => 1 - Real.exp (-2 * u))
      (2 * Real.exp (-2 * t)) t := by
    apply ((((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp).const_sub 1).congr_deriv
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((show Continuous (fun u : ℝ => 2 * Real.exp (-2 * u)) by fun_prop).intervalIntegrable _ _)]
  simp

theorem heat_gain (z : X) (T : ℝ) :
    cumulative z T =
      ∑ b, ((pair.phase b).e (Function.update z 0 T) - (pair.phase b).e (Function.update z 0 0)) := by
  rw [integrated]
  simp [Fintype.sum_bool,pair,body,temperature]
  ring

theorem saturation (z : X) : Tendsto (cumulative z) atTop (nhds 1) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  simp only [show cumulative z = (fun t => 1 - Real.exp (-2 * t)) from funext (integrated z)]
  simpa [Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub h

end Kasumi.Coupled.Relax
#print axioms Kasumi.Coupled.Relax.positive
#print axioms Kasumi.Coupled.Relax.stress_eq
#print axioms Kasumi.Coupled.Relax.smooth
#print axioms Kasumi.Coupled.Relax.spatial
#print axioms Kasumi.Coupled.Relax.homogeneous
#print axioms Kasumi.Coupled.Relax.gradient
#print axioms Kasumi.Coupled.Relax.continuity
#print axioms Kasumi.Coupled.Relax.resistance_eq
#print axioms Kasumi.Coupled.Relax.impulse
#print axioms Kasumi.Coupled.Relax.exp_square
#print axioms Kasumi.Coupled.Relax.stored
#print axioms Kasumi.Coupled.Relax.source
#print axioms Kasumi.Coupled.Relax.energy
#print axioms Kasumi.Coupled.Relax.solution
#print axioms Kasumi.Coupled.Relax.heat
#print axioms Kasumi.Coupled.Relax.heat_pos
#print axioms Kasumi.Coupled.Relax.work
#print axioms Kasumi.Coupled.Relax.visc
#print axioms Kasumi.Coupled.Relax.integrated
#print axioms Kasumi.Coupled.Relax.heat_gain
#print axioms Kasumi.Coupled.Relax.saturation
