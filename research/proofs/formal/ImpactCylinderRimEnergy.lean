import ImpactCylinder
import ImpactMoving

/-! Transport of the graph energy for any homogeneous anisotropic integrand
satisfying the variational rule, with no isotropy or separation assumption. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


variable {S : Sheet} (v : Vec) (E : Energy S)

theorem first_variation_vector (y u : Vec) :
    fderiv ℝ E.L y u = ∑ j, E.P j y * fderiv ℝ (d j S.h) y u := by
  have hu : u = ∑ i, u i • Surface.step i := by
    ext j
    simp [Finset.sum_apply,Surface.step,Pi.single_apply]
  rw [hu]
  have hL (i : Axis) : fderiv ℝ E.L y (Surface.step i) =
      ∑ j, E.P j y * fderiv ℝ (d j S.h) y (Surface.step i) := E.rule i y
  simp only [map_sum,map_smul,smul_eq_mul,hL,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem transported_rule (i : Axis) (y : Vec) :
    d i (E.L ∘ Boost.chart v S.k.succ) y =
      ∑ j, E.P j (Boost.chart v S.k.succ y) * d i (d j (advect S v).h) y := by
  have h (f : Function3) (hf : ContDiff ℝ 1 f) :
      d i (f ∘ Boost.chart v S.k.succ) y =
        fderiv ℝ f (Boost.chart v S.k.succ y)
          (fderiv ℝ (Boost.chart v S.k.succ) y (Surface.step i)) := by
    rw [d,fderiv_comp _ (hf.differentiable le_rfl _)
      ((Boost.chart_smooth v S.k.succ).differentiable le_rfl _)]
    rfl
  rw [h E.L E.smooth,first_variation_vector]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = 0
  · rw [hj,E.staticEnergy]
    simp
  have hs : d j (advect S v).h = d j S.h ∘ Boost.chart v S.k.succ :=
    funext fun z => advect_slope S v z j hj
  rw [hs,h _ (slope_smooth S j)]

def transportEnergy : Energy (advect S v) where
  L := E.L ∘ Boost.chart v S.k.succ
  P := fun j => E.P j ∘ Boost.chart v S.k.succ
  smooth := E.smooth.comp (Boost.chart_smooth _ _)
  regular := fun j => (E.regular j).comp (Boost.chart_smooth _ _)
  staticEnergy := by rw [E.staticEnergy]; rfl
  rule := transported_rule v E

theorem transported_potential (y : Vec) :
    potential (transportEnergy v E) y = potential E (Boost.chart v S.k.succ y) := by
  unfold potential Surface.div
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = 0
  · simp [hi,(transportEnergy v E).staticEnergy,E.staticEnergy,d]
  have h := differentiate ((transportEnergy v E).regular i) i y
  simp only [transportEnergy,Function.comp_apply,chart_perturbed v y _ i hi] at h
  exact h.unique (differentiate (E.regular i) i _)

theorem transported_force (y : Vec) :
    force (transportEnergy v E) y = force E (Boost.chart v S.k.succ y) := by
  funext i
  rw [force,force,transported_potential,advect_conormal]

theorem transported_power (y : Vec) :
    Surface.power (transportEnergy v E) y = Surface.power E (Boost.chart v S.k.succ y) +
      dot (force E (Boost.chart v S.k.succ y)) v := by
  simp only [Surface.power,force,transported_potential,advect_time,dot,
    mul_add,Finset.mul_sum,mul_assoc]

theorem transport_isotropic (σ : ℝ) :
    transportEnergy v (isotropic S σ) = isotropic (advect S v) σ := by
  unfold transportEnergy isotropic
  congr 1
  · funext y
    simp only [Function.comp_apply,advect_jacobian]
  funext i y
  simp only [Function.comp_apply,advect_ratio]

theorem transported_storage (φ : Scalar) :
    area (graph (advect S v)) (energyFlow (transportEnergy v E) 0) (φ ∘ Boost.pull v) =
      area (graph S) (energyFlow E 0) φ := by
  simp only [funext (energy_store _)]
  exact advect_area _ _ _ _

theorem transported_momentum_work (i : Axis) {φ : Scalar} (hp : Test φ) :
    pairing (advect S v) (momentumFlow (transportEnergy v E) i) (φ ∘ Boost.pull v) =
      pairing S (momentumFlow E i) φ := by
  rw [force_work _ _ (Boost.probe_test v hp),force_work _ _ hp]
  simp only [transported_force]
  exact advect_area S v (fun y => force E y i) φ

theorem transported_energy_work {φ : Scalar} (hp : Test φ) :
    pairing (advect S v) (energyFlow (transportEnergy v E)) (φ ∘ Boost.pull v) =
      pairing S (energyFlow E) φ +
        dot (fun i => pairing S (momentumFlow E i) φ) v := by
  have he : Surface.power (transportEnergy v E) =
      (fun y => Surface.power E y + dot (force E y) v) ∘ Boost.chart v S.k.succ :=
    funext (transported_power v E)
  rw [power_work _ (Boost.probe_test v hp),he,advect_area,power_work _ hp]
  have h := area_able (graph S) (nice (power_continuous E)) (nice hp.smooth.continuous) hp.cpt
  have hi (i : Axis) (_ : i ∈ Finset.univ) :
      Integrable (fun y => force E y i * φ (face (graph S) y) * v i) volume :=
    (area_able (graph S) (nice (force_continuous E i)) (nice hp.smooth.continuous)
      hp.cpt).mul_const (v i)
  simp only [force_work _ _ hp,area,dot,add_mul,Finset.sum_mul,
    mul_right_comm (force E _ _) (v _)]
  erw [integral_add h (integrable_finset_sum _ hi),integral_finset_sum _ hi]
  simp only [integral_mul_const]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.first_variation_vector
#print axioms Kasumi.Impact.Atlas.Cylinder.transported_rule
#print axioms Kasumi.Impact.Atlas.Cylinder.transported_potential
#print axioms Kasumi.Impact.Atlas.Cylinder.transported_force
#print axioms Kasumi.Impact.Atlas.Cylinder.transported_power
#print axioms Kasumi.Impact.Atlas.Cylinder.transport_isotropic
#print axioms Kasumi.Impact.Atlas.Cylinder.transported_storage
#print axioms Kasumi.Impact.Atlas.Cylinder.transported_momentum_work
#print axioms Kasumi.Impact.Atlas.Cylinder.transported_energy_work
