import GeneralSlideField

/-! Derivatives of the actual shear and temperature fields along all
four coordinate directions. The two constitutive laws hold throughout. -/
noncomputable section
namespace Kasumi.General.Slide
open Coupled Finset

variable (s : ℝ) (c i : Bool) (x : X) (k : Slot)

theorem coordinate (l : Slot) :
    HasDerivAt (fun t => ray k x t l) (basis k l) 0 := by
  simpa [ray] using ((hasDerivAt_id' (0 : ℝ)).mul_const (basis k l)).const_add (x l)

theorem distance_rate :
    HasDerivAt (fun t => distance s (ray k x t)) (basis k 1 - s * basis k 0) 0 :=
  (coordinate x k 1).sub ((coordinate x k 0).const_mul s)

theorem drift_rate :
    HasDerivAt (fun t => drift (ray k x t)) (drift x * (-2 * basis k 0)) 0 := by
  simpa only [drift, ray_zero] using ((coordinate x k 0).const_mul (-2 : ℝ)).exp

theorem velocity_rate (j : Axis) :
    dx k (fun z => (field s c i).v z j) x =
    if j = 1 then basis k 1 - s * basis k 0 + sign i * (drift x * (-2 * basis k 0))
    else 0 := by
  have hv := along ((regular s c i x).velocity j) k
  by_cases e : j = 1
  · subst j
    simp +decide only [field, if_true, if_false, show (1 : Axis) ≠ 0 by decide] at hv ⊢
    exact hv.unique (((distance_rate s x k).add_const (offset c)).add
      ((drift_rate x k).const_mul (sign i)))
  · rw [if_neg e]
    apply hv.unique
    by_cases h : j = 0 <;> simp only [field, e, h, if_false, if_true] <;>
      exact hasDerivAt_const _ _

theorem energy_rate :
    dx k (field s c i).e x =
      basis k 0 + 2 * (drift x)^2 * basis k 0 - offset c * (basis k 1 - s * basis k 0) := by
  have h := ((coordinate x k 0).const_add 2).sub (((drift_rate x k).pow 2).div_const 2)
  have d := h.sub ((distance_rate s x k).const_mul (offset c))
  rw [(along ((energy_c1 s c i).differentiable le_rfl x) k).unique d]
  simp only [ray_zero]
  norm_num
  ring

theorem grad (j l : Axis) : (field s c i).grad x j l = shear j l := by
  rw [Bulk.Field.grad, velocity_rate]
  fin_cases l <;> simp +decide [basis, Pi.single_apply, shear]

theorem newton (j l : Axis) :
    (field s c i).τ x j l = (field s c i).grad x j l + (field s c i).grad x l j := by
  rw [grad, grad]
  rfl

theorem fourier (j : Axis) : (field s c i).q x j = -dx j.succ (field s c i).e x := by
  rw [energy_rate]
  fin_cases j <;> simp +decide [field, basis, Pi.single_apply]

theorem point_viscous : (point s c i x).viscous = 1 := by
  simp only [Bulk.Point.viscous, point, Bulk.Field.viscous, contract, grad]
  simp +decide [field, shear, Fin.sum_univ_three]

theorem point_compression : (point s c i x).compression = 0 := by
  simp only [Bulk.Point.compression, point, Bulk.Field.compression, trace, grad]
  simp +decide [shear, Fin.sum_univ_three]

theorem mass_rate : dx k ((field s c i).mass k) x = 0 := by
  refine Coupled.Shear.unchanged ((regular s c i x).m k) ?_
  intro t
  cases k using Fin.cases with
  | zero => rfl
  | succ j =>
    simp only [Bulk.Field.mass, Fin.cases_succ]
    fin_cases j <;> simp +decide [field, speed, distance, drift, ray, basis, Pi.single_apply]

theorem continuity : divergence (field s c i).mass x = 0 :=
  sum_eq_zero fun j _ => mass_rate s c i x j

end Kasumi.General.Slide
#print axioms Kasumi.General.Slide.coordinate
#print axioms Kasumi.General.Slide.distance_rate
#print axioms Kasumi.General.Slide.drift_rate
#print axioms Kasumi.General.Slide.velocity_rate
#print axioms Kasumi.General.Slide.energy_rate
#print axioms Kasumi.General.Slide.grad
#print axioms Kasumi.General.Slide.newton
#print axioms Kasumi.General.Slide.fourier
#print axioms Kasumi.General.Slide.point_viscous
#print axioms Kasumi.General.Slide.point_compression
#print axioms Kasumi.General.Slide.mass_rate
#print axioms Kasumi.General.Slide.continuity
