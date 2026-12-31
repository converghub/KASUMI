import ImpactDiffuseFrontRegime

/-!
An isobarically stratifiable caloric material. Positive pressure, positive temperature, and a
strictly positive Hessian throughout the positive half-plane.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Rail (chart_coord_smooth chart_coord_deriv)
variable (D : Regime)

def energy (p : Plane) := D.A*(p 0)⁻¹ + D.B*Real.exp (p 1)
def slope (p v : Plane) := D.A*(-v 0 / (p 0)^2) + D.B*(Real.exp (p 1)*v 1)

variable (x v : Plane) (t : ℝ)

theorem regular (hx : 0 < x 0) : ContDiffAt ℝ (⊤ : ℕ∞) (energy D) x :=
  (contDiffAt_const.mul ((chart_coord_smooth 0 x).inv hx.ne')).add
    (contDiffAt_const.mul (chart_coord_smooth 1 x).exp)

theorem first (ht : 0 < line x v t 0) :
    HasDerivAt (fun s => energy D (line x v s)) (slope D (line x v t) v) t :=
  (((chart_coord_deriv 0 x v t).inv ht.ne').const_mul D.A).add
    ((chart_coord_deriv 1 x v t).exp.const_mul D.B)

theorem second (ht : 0 < line x v t 0) :
    HasDerivAt (deriv (fun s => energy D (line x v s)))
      (D.A*(2*(v 0)^2 / (line x v t 0)^3) + D.B*(Real.exp (line x v t 1)*(v 1)^2)) t := by
  have hv := chart_coord_deriv 0 x v t
  have hr : deriv (fun s => energy D (line x v s)) =ᶠ[𝓝 t]
      (fun s => slope D (line x v s) v) := by
    filter_upwards [hv.continuousAt.eventually (eventually_gt_nhds ht)] with a ha
    exact (first D x v a ha).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ hr
  apply ((((hasDerivAt_const t (-v 0)).div (hv.pow 2) (pow_ne_zero _ ht.ne')).const_mul D.A).add
    (((chart_coord_deriv 1 x v t).exp.mul_const (v 1)).const_mul D.B)).congr_deriv
  norm_num
  field_simp
  ring

theorem gradient (hx : 0 < x 0) : fderiv ℝ (energy D) x v = slope D x v := by
  have h := first D x v 0 (by rwa [line_zero])
  rw [line_zero] at h
  exact (Envelope.variation ((regular D x hx).differentiableAt (by norm_num)) v).unique h

theorem strictly (ht : 0 < line x v t 0) (hv : v ≠ 0) :
    0 < deriv (deriv (fun s => energy D (line x v s))) t := by
  rw [(second D x v t ht).deriv]
  have ha := D.A_pos
  have hb := D.B_pos
  by_cases he : v 0 = 0
  · have hs : v 1 ≠ 0 := by
      intro hz
      apply hv
      ext i
      fin_cases i
      · exact he
      · exact hz
    positivity
  positivity

theorem stable : Envelope.Stable (energy D) := by
  intro p hp
  refine ⟨regular D _ hp,?_,fun y w s h hw => strictly D y w s (h.symm ▸ hp) hw⟩
  have hp' : 0 < p 0 := hp
  simp only [cone,mem_setOf_eq,gradient D _ _ hp',slope,Envelope.fst,Envelope.snd,
    neg_zero,zero_div,zero_add,mul_one,mul_zero,add_zero]
  exact ⟨mul_neg_of_pos_of_neg D.A_pos (div_neg_of_neg_of_pos (by norm_num) (by positivity)),
    mul_pos D.B_pos (Real.exp_pos _)⟩

theorem tight (x : Plane) (hx : x ∈ positive) : TightAt 0 cone (energy D) x :=
  Observation.unconstrained.mpr (stable D x hx)

def caloric := Rail.Stability.tagged (stable D) (show (0:ℝ)<1 from one_pos)

theorem chart (τ s : ℝ) : (caloric D).U τ s = D.A*τ⁻¹ + D.B*Real.exp s := by
  simp [caloric,Rail.Stability.tagged,Rail.Stability.encode,energy,Envelope.fst,Envelope.snd]

theorem thermal_rate (τ s : ℝ) : HasDerivAt ((caloric D).U τ) (D.B*Real.exp s) s := by
  simp_rw [show (caloric D).U τ = fun a => D.A*τ⁻¹+D.B*Real.exp a from funext (chart D τ)]
  exact ((Real.hasDerivAt_exp s).const_mul D.B).const_add _

theorem pressure_rate (τ s : ℝ) (ht : 0 < τ) :
    HasDerivAt (fun a => (caloric D).U a s) (-(D.A/τ^2)) τ := by
  simp_rw [chart]
  apply ((((hasDerivAt_id' τ).inv ht.ne').const_mul D.A).add_const _).congr_deriv
  ring

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.regular
#print axioms Kasumi.Impact.Atlas.DiffuseFront.first
#print axioms Kasumi.Impact.Atlas.DiffuseFront.second
#print axioms Kasumi.Impact.Atlas.DiffuseFront.gradient
#print axioms Kasumi.Impact.Atlas.DiffuseFront.strictly
#print axioms Kasumi.Impact.Atlas.DiffuseFront.stable
#print axioms Kasumi.Impact.Atlas.DiffuseFront.tight
#print axioms Kasumi.Impact.Atlas.DiffuseFront.chart
#print axioms Kasumi.Impact.Atlas.DiffuseFront.thermal_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.pressure_rate
