import grid_integer_scales

namespace Kasumi.Grid.Integer.Model

noncomputable section
variable {I R : Type} (m : Model I R) (a : Input I)

variable [Fintype I] [Fintype R]

theorem residual_zero :
    m.mesh.residual m.h (m.meanForce a) (m.old a) (m.next a) = scaled m.P (m.R0 a) := by
  funext i
  rw [Mesh.residual,m.load_zero]
  simp only [mesh,meanForce,next,old,scaled,Input.nextV,h,Pi.add_apply,R0,Input.delta,
    P,loadScale]
  push_cast
  have := m.time
  have := m.scale
  have := m.unit
  have := m.volume
  field_simp
  ring

theorem residual_one :
    m.h • (m.mesh.load (m.h • m.midV a) (m.change a) - m.changeForce a) =
      scaled m.P (m.R1 a) := by
  rw [m.load_one]
  funext i
  simp only [h,changeForce,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,scaled,R1,P,loadScale]
  push_cast
  have := m.time
  have := m.scale
  have := m.unit
  have := m.volume
  field_simp
  ring

theorem residual_two :
    (m.h^2/2) • m.mesh.load (m.change a) 0 = scaled m.P (m.R2 a) := by
  rw [m.load_two]
  funext i
  simp only [h,Pi.smul_apply,smul_eq_mul,scaled,P]
  push_cast
  ring

omit [Fintype R] in
theorem dual_scaled_sq (z : Vector I) :
    m.mesh.dual (scaled m.P z)^2 = (m.cost z:ℝ) := by
  rw [Mesh.dual_sq,cost,weighted]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mesh,scaled]
  have := m.volume
  have := m.P_pos
  have := m.positive i
  field_simp
  exact mul_comm _ _

omit [Fintype R] in
theorem dual_scaled (z : Vector I) :
    m.mesh.dual (scaled m.P z) = Real.sqrt (m.cost z:ℝ) := by
  rw [← m.dual_scaled_sq,Real.sqrt_sq (show 0 ≤ m.mesh.dual _ from Real.sqrt_nonneg _)]

theorem heat_scaled (z : Vector I) (c : Fin 4) :
    m.h * m.mesh.heat c (scaled m.S z) = (m.heat z c:ℝ)/m.heatScale := by
  rw [Mesh.heat,heat]
  push_cast
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [m.row_scaled]
  simp only [mesh,h,heatScale,P]
  split
  · push_cast
    ring
  · simp

theorem residual_work :
    pairing (m.mesh.residual m.h (m.meanForce a) (m.old a) (m.next a)) (m.midV a) =
    (m.work a:ℝ)/m.heatScale := by
  rw [m.residual_zero,pairing,work]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [scaled,midV,heatScale]
  push_cast
  ring

end
end Kasumi.Grid.Integer.Model

#print axioms Kasumi.Grid.Integer.Model.residual_zero
#print axioms Kasumi.Grid.Integer.Model.residual_one
#print axioms Kasumi.Grid.Integer.Model.residual_two
#print axioms Kasumi.Grid.Integer.Model.dual_scaled_sq
#print axioms Kasumi.Grid.Integer.Model.dual_scaled
#print axioms Kasumi.Grid.Integer.Model.heat_scaled
#print axioms Kasumi.Grid.Integer.Model.residual_work
