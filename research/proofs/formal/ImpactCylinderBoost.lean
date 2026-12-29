import ImpactCylinderGeometry
import ImpactMovingFrame

/-! Translation of a spatial graph as a twice differentiable sheet.
These identities hold on the entire graph, including the continuation of the arc. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled PhaseAffine Surface

def advect (S : Sheet) (c : Vec) : Sheet where
  k := S.k
  h := fun y => c S.k * y 0 + S.h (Boost.chart c S.k.succ y)
  smooth := (contDiff_const.mul (contDiff_apply ℝ ℝ 0)).add
    (S.smooth.comp (contDiff_pi.mpr fun i => (contDiff_apply ℝ ℝ i).sub
      (contDiff_const.mul (contDiff_apply ℝ ℝ 0))))

variable (S : Sheet) (c y : Vec)

theorem advect_graph : graph (advect S c) = Boost.graph c (graph S) := by
  simp only [graph,advect,Boost.graph,Fin.cases_succ,add_comm]

theorem advect_face :
    Boost.pull c (face (graph (advect S c)) y) =
      face (graph S) (Boost.chart c S.k.succ y) := by
  rw [advect_graph]
  exact Boost.face_graph c (g := graph S) (Fin.succ_ne_zero _) y

theorem chart_perturbed (n : Slot) (i : Axis) (hi : i ≠ 0) (t : ℝ) :
    Boost.chart c n (perturbed i y t) = perturbed i (Boost.chart c n y) t := by
  funext k
  simp [Boost.chart,Boost.shear,perturbed,Surface.step,Pi.single_apply,Ne.symm hi]
  ring

theorem advect_slope (i : Axis) (hi : i ≠ 0) :
    d i (advect S c).h y = d i S.h (Boost.chart c S.k.succ y) := by
  have h := differentiate ((advect S c).smooth.of_le (by norm_num)) i y
  have e (t : ℝ) : (advect S c).h (perturbed i y t) =
      c S.k * y 0 + S.h (perturbed i (Boost.chart c S.k.succ y) t) := by
    have et : perturbed i y t 0 = y 0 := by
      simp [perturbed,Surface.step,Pi.single_apply,Ne.symm hi]
    simp only [advect,et,chart_perturbed c y _ i hi]
  simp only [e] at h
  exact h.unique ((differentiate (S.smooth.of_le (by norm_num)) i _).const_add _)

theorem advect_conormal :
    conormal (advect S c) y = conormal S (Boost.chart c S.k.succ y) := by
  have h (j : Fin 2) := advect_slope S c y j.succ (Fin.succ_ne_zero _)
  simp only [conormal,h]
  rfl

theorem advect_jacobian :
    jacobian (advect S c) y = jacobian S (Boost.chart c S.k.succ y) := by
  rw [jacobian,m2,advect_slope S c y 1 (by decide),advect_slope S c y 2 (by decide)]
  rfl

theorem advect_normal :
    unitNormal (advect S c) y = unitNormal S (Boost.chart c S.k.succ y) := by
  funext i
  simp only [unitNormal,advect_conormal,advect_jacobian]

theorem advect_time :
    d 0 (advect S c).h y = d 0 S.h (Boost.chart c S.k.succ y) +
      dot (conormal S (Boost.chart c S.k.succ y)) c := by
  have h := Boost.speed_graph c (g := graph S) (Fin.succ_ne_zero _)
    (face (graph (advect S c)) y)
  rw [←advect_graph,advect_face,time_level,time_level,spatial_level] at h
  simpa only [face,graph,project_ins] using h

theorem advect_velocity :
    velocity (advect S c) y = velocity S (Boost.chart c S.k.succ y) +
      dot (unitNormal S (Boost.chart c S.k.succ y)) c := by
  simp only [velocity,advect_time,advect_jacobian,add_div,dot,unitNormal,
    div_mul_eq_mul_div,Finset.sum_div]

theorem advect_ratio (i : Axis) :
    slopeRatio (advect S c) i y = slopeRatio S i (Boost.chart c S.k.succ y) := by
  by_cases hi : i = 0
  · simp [slopeRatio,hi]
  rw [slopeRatio,if_neg hi,advect_slope S c y i hi,advect_jacobian,slopeRatio,if_neg hi]

theorem advect_curvature :
    curvature (advect S c) y = curvature S (Boost.chart c S.k.succ y) := by
  unfold curvature Surface.div
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = 0
  · subst i
    have hz (T : Sheet) : slopeRatio T 0 = fun _ => 0 := by funext z; simp [slopeRatio]
    simp [hz,d]
  have h := differentiate (slopeRatio_smooth (advect S c) i) i y
  simp only [advect_ratio,chart_perturbed c y _ i hi] at h
  exact h.unique (differentiate (slopeRatio_smooth S i) i _)

theorem advect_force (σ : ℝ) : force (isotropic (advect S c) σ) y =
    force (isotropic S σ) (Boost.chart c S.k.succ y) := by
  simp only [force_isotropic,advect_jacobian,advect_normal,advect_curvature]

theorem advect_power (σ : ℝ) : Surface.power (isotropic (advect S c) σ) y =
    Surface.power (isotropic S σ) (Boost.chart c S.k.succ y) +
      dot (force (isotropic S σ) (Boost.chart c S.k.succ y)) c := by
  simp only [Surface.power,force,curvature_force,advect_curvature,advect_time,
    dot,mul_add,Finset.mul_sum,mul_assoc]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.advect_graph
#print axioms Kasumi.Impact.Atlas.Cylinder.advect_face
#print axioms Kasumi.Impact.Atlas.Cylinder.chart_perturbed
#print axioms Kasumi.Impact.Atlas.Cylinder.advect_slope
#print axioms Kasumi.Impact.Atlas.Cylinder.advect_conormal
#print axioms Kasumi.Impact.Atlas.Cylinder.advect_jacobian
#print axioms Kasumi.Impact.Atlas.Cylinder.advect_normal
#print axioms Kasumi.Impact.Atlas.Cylinder.advect_time
#print axioms Kasumi.Impact.Atlas.Cylinder.advect_velocity
#print axioms Kasumi.Impact.Atlas.Cylinder.advect_ratio
#print axioms Kasumi.Impact.Atlas.Cylinder.advect_curvature
#print axioms Kasumi.Impact.Atlas.Cylinder.advect_force
#print axioms Kasumi.Impact.Atlas.Cylinder.advect_power
