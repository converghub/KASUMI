import ImpactSurfaceLaw

/-! A continuous charge on a graph can be carried by a current constant on the transverse lines. Tangential derivatives of the charge are unnecessary. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Surface
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

def lift (g : Graph) (f : Function3) (t : ℝ) : Current :=
  fun k x => if k = g.n then t * f (project g.n x) else 0

variable {g : Graph} {f : Function3}

theorem lifted (a : ℝ) (hf : Continuous f) (k : Slot) :
    Continuous (lift g f a k) := by
  unfold lift
  split_ifs
  · exact continuous_const.mul (hf.comp (project_smooth _).continuous)
  exact continuous_const

theorem lift_normal (g : Graph) (f : Function3) (t : ℝ) (φ : Scalar) (x : X) :
    Wedge.work φ (lift g f t) x = t * f (project g.n x) * dx g.n φ x := by
  simp [Wedge.work,lift,ite_mul]

theorem lift_rate (g : Graph) (f : Function3) (t : ℝ) (x : X) :
    HasLineDerivAt ℝ (lift g f t g.n) 0 x (basis g.n) := by
  have h (r : ℝ) : project g.n (x + r • basis g.n) = project g.n x := by
    ext j
    simp [project,basis,Pi.single_apply,Fin.succAbove_ne]
  change HasDerivAt (fun r : ℝ => lift g f t g.n (x + r • basis g.n)) 0 0
  simp only [lift,if_true,h]
  exact hasDerivAt_const _ _

theorem lift_weak (g : Graph) (hf : Continuous f) (t : ℝ) :
    Weak (lift g f t) (volumeTerm 0) := by
  refine ⟨fun i => nice (lifted t hf i),volume_stable (nice continuous_const),?_⟩
  intro φ hp
  have hl := lifted (g := g) t hf g.n
  have h₁ : Integrable (fun x => (0:ℝ) * φ x) volume := by simp
  have h₂ : Integrable (fun x => lift g f t g.n x * dx g.n φ x) volume :=
    (hl.mul ((hp.smooth.continuous_fderiv le_rfl).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hp.cpt.fderiv_apply ℝ _).mul_left
  have h₃ : Integrable (fun x => lift g f t g.n x * φ x) volume :=
    (hl.mul hp.smooth.continuous).integrable_of_hasCompactSupport hp.cpt.mul_left
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (v := basis g.n)
    (f := lift g f t g.n) (f' := fun _ => 0) (g := φ) (g' := dx g.n φ)
    h₁ h₂ h₃ (lift_rate _ _ _) (fun x => along (hp.smooth.differentiable le_rfl x) g.n)
  simpa [lift_normal,volumeTerm,lift] using h

end Kasumi.Impact.Atlas.Surface
#print axioms Kasumi.Impact.Atlas.Surface.lifted
#print axioms Kasumi.Impact.Atlas.Surface.lift_normal
#print axioms Kasumi.Impact.Atlas.Surface.lift_rate
#print axioms Kasumi.Impact.Atlas.Surface.lift_weak
