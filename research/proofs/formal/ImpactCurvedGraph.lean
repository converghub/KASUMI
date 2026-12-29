import ImpactAtlasEstimate
import CoupledFront

/-! A stationary material sheet and a travelling shock. The sheet has no
smallness restriction. Its intersection with the shock is an entire moving
curve, null in both surface measures. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine

structure Sheet where
  h : ℝ → ℝ
  smooth : ContDiff ℝ 1 h

def wall (H : Sheet) : Graph :=
  ⟨2,fun y => H.h (y 2),H.smooth.comp (contDiff_apply ℝ ℝ (2 : Axis))⟩

def shock (D : ℝ) : Graph :=
  ⟨1,fun y => D * y 0,contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Axis))⟩

variable (H : Sheet) (D : ℝ) (x : X)

theorem wall_level : level (wall H) x = x 2 - H.h (x 3) := rfl

theorem shock_level : level (shock D) x = x 1 - D*x 0 := rfl

theorem shock_face (y : Vec) : face (shock D) y = ![y 0,D*y 0,y 1,y 2] := by
  funext k
  fin_cases k
  · exact ins_other (1 : Slot) _ y 0
  · exact ins_self (1 : Slot) _ y
  · exact ins_other (1 : Slot) _ y 1
  exact ins_other (1 : Slot) _ y 2

theorem wall_face (y : Vec) : face (wall H) y = ![y 0,y 1,H.h (y 2),y 2] := by
  funext k
  fin_cases k
  · exact ins_other (2 : Slot) _ y 0
  · exact ins_other (2 : Slot) _ y 1
  · exact ins_self (2 : Slot) _ y
  exact ins_other (2 : Slot) _ y 2

theorem ray_deriv (k j : Slot) :
    HasDerivAt (fun t => (ray k x t) j) (basis k j) 0 := by
  simpa [ray] using ((hasDerivAt_id' (0:ℝ)).mul_const (basis k j)).const_add (x j)

theorem shock_dx (k : Slot) :
    dx k (level (shock D)) x = basis k 1 - D*basis k 0 := by
  have d := along ((level_smooth (shock D)).differentiable le_rfl x) k
  exact d.unique ((ray_deriv x k 1).sub ((ray_deriv x k 0).const_mul D))

theorem wall_dx (k : Slot) :
    dx k (level (wall H)) x = basis k 2 - deriv H.h (x 3)*basis k 3 := by
  have d := along ((level_smooth (wall H)).differentiable le_rfl x) k
  have r := (H.smooth.differentiable le_rfl _).hasDerivAt.comp 0 (ray_deriv x k 3)
  rw [d.unique ((ray_deriv x k 2).sub r),ray_zero]

theorem shock_frame : Flow.Frame (shock D) x Crossing.ν D 1 := by
  refine ⟨one_pos,by simp [dot,Crossing.ν,Fin.sum_univ_three],fun j => ?_,?_⟩
  · fin_cases j <;> simp +decide [Flow.space,shock_dx,basis,Pi.single_apply,Crossing.ν]
  simp +decide [Flow.speed,shock_dx,basis,Pi.single_apply]

theorem wall_frame : ∃ n a, Flow.Frame (wall H) x n 0 a ∧ n 0 = 0 ∧
    a^2 = 1 + (deriv H.h (x 3))^2 := by
  have h : Flow.space (wall H) x ≠ 0 := by
    intro e
    have d := congrFun e 1
    simp +decide [Flow.space,wall_dx,basis,Pi.single_apply] at d
  obtain ⟨n,v,a,t⟩ := Flow.frame_exists _ _ h
  have hv := t.temporal
  have hn := t.spatial 0
  have he : 0 = a*v := by simpa +decide [Flow.speed,wall_dx,basis,Pi.single_apply] using hv
  have hn' : 0 = a*n 0 := by simpa +decide [Flow.space,wall_dx,basis,Pi.single_apply] using hn
  have vz := (mul_eq_zero.mp he.symm).resolve_left t.area.ne'
  subst v
  refine ⟨n,a,t,(mul_eq_zero.mp hn'.symm).resolve_left t.area.ne',?_⟩
  have ha : dot (Flow.space (wall H) x) (Flow.space (wall H) x) = a^2 * dot n n := by
    simp only [dot,t.spatial,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [t.unit,mul_one] at ha
  rw [←ha]
  simp +decide [dot,Fin.sum_univ_three,Flow.space,wall_dx,basis,Pi.single_apply,pow_two]

def crossing (t z : ℝ) : X := ![t,D*t,H.h z,z]

theorem common (t z : ℝ) :
    level (wall H) (crossing H D t z) = 0 ∧ level (shock D) (crossing H D t z) = 0 := by
  simp [wall_level,shock_level,crossing]

theorem wall_look (s : ℝ) (y : Vec) :
    look (wall H) (shock D) s y = level (shock D) (face (wall H) y) := by
  unfold look
  split
  · rename_i h
    rw [h]
    simp +decide [wall,shock_dx,basis,Pi.single_apply]
  rfl

theorem shock_ae : ∀ᵐ y ∂volume, level (wall H) (face (shock D) y) ≠ 0 := by
  filter_upwards [touch (shock D) (wall H)] with y hy h
  apply hy h
  simp +decide [shock,wall_dx,basis,Pi.single_apply]

theorem wall_ae : ∀ᵐ y ∂volume, level (shock D) (face (wall H) y) ≠ 0 := by
  filter_upwards [touch (wall H) (shock D)] with y hy h
  apply hy h
  simp +decide [wall,shock_dx,basis,Pi.single_apply]

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.wall_level
#print axioms Kasumi.Impact.Atlas.Curved.shock_level
#print axioms Kasumi.Impact.Atlas.Curved.shock_face
#print axioms Kasumi.Impact.Atlas.Curved.wall_face
#print axioms Kasumi.Impact.Atlas.Curved.ray_deriv
#print axioms Kasumi.Impact.Atlas.Curved.shock_dx
#print axioms Kasumi.Impact.Atlas.Curved.wall_dx
#print axioms Kasumi.Impact.Atlas.Curved.shock_frame
#print axioms Kasumi.Impact.Atlas.Curved.wall_frame
#print axioms Kasumi.Impact.Atlas.Curved.common
#print axioms Kasumi.Impact.Atlas.Curved.wall_look
#print axioms Kasumi.Impact.Atlas.Curved.shock_ae
#print axioms Kasumi.Impact.Atlas.Curved.wall_ae
