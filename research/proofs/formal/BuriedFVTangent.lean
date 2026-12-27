import BuriedFVReduced

/-! The pressure cutoff is inactive on a neighbourhood of every admissible trajectory point, including t = 0. -/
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

variable {U H : ℝ → ℝ} {u v : ℝ}
structure Tangent (a : Range) (U H : ℝ → ℝ) (t u v : ℝ) : Prop where
  admissible : Box a (U t) (H t)
  slip : HasDerivAt U u t
  contrast : HasDerivAt H v t
  momentum : density a*u = -kappa*U t
  thermal : density a*v = -2*H t

variable (w : Tangent a U H t u v)
include w
theorem mixed_derivative :
    HasDerivAt (fun s => mixed (U s) (H s)) (v+U t*u) t := by
  convert w.contrast.add ((w.slip.pow 2).div_const 2) using 1
  norm_num
  ring

theorem total_derivative (i : I) :
    HasDerivAt (fun s => energy a D B α (U s) (H s) L i) (work B (U t) (H t) i) t := by
  simp_rw [linearE]
  convert (((((w.slip.const_mul (s i*B)).const_add (baseE a D B α)).add
    ((mixed_derivative w).const_mul (tilt i))).const_mul (j i*density a)).add_const
    (L i)) using 1
  rw [sourceE]
  linear_combination -j i*(s i*B+tilt i*U t)*w.momentum - j i*tilt i*w.thermal

theorem solve_ode :
    SolveAt L hL (fun r => phase a D B α (U r) (H r)) t := by
  refine ⟨fun _ => hasDerivAt_const _ _,?_,?_⟩
  · intro i k
    rw [push_row D B α w.admissible]
    fin_cases k
    · exact hasDerivAt_const t (j i*density a*D)
    · convert ((w.slip.const_mul (s i)).const_add B).const_mul (j i*density a) using 1
      change -(j i*(s i*kappa*U t)) = _
      linear_combination -j i*s i*w.momentum
    exact hasDerivAt_const t (j i*density a*0)
  intro i
  rw [power_row D B α L hL w.admissible]
  have hc : ContinuousAt (fun r => temp a α (U r) (H r) i) t := by
    have hu := w.slip.continuousAt
    have hh := w.contrast.continuousAt
    unfold temp mean
    fun_prop
  apply (total_derivative D B α L w i).congr_of_eventuallyEq
  filter_upwards [hc.eventually (lt_mem_nhds (temp_gt α w.admissible i))] with r hr
  change 1/2 < temp a α (U r) (H r) i at hr
  norm_num [totalE,FrontHeat.E,FrontHeat.U,g,phase,max_eq_right hr.le,flow,
    Fin.sum_univ_three,energy]
  ring

theorem solve_evolution :
    Evolution D L hL (fun r => row a D α (U r) (H r)) t :=
  evolve D L hL (contacts D α L hL) fun B => solve_ode D B α L hL w

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.mixed_derivative
#print axioms Kasumi.BuriedFV.total_derivative
#print axioms Kasumi.BuriedFV.solve_ode
#print axioms Kasumi.BuriedFV.solve_evolution
