import grid_integer_dense
import grid_midpoint

namespace Kasumi.Grid.Integer.Model

noncomputable section
variable {I R : Type} (m : Model I R) (a : Input I)

/-! All entries of the energy account have the same denominator P*S.
The stored energy variable uses the mesh square (twice the energy).
The residual contribution keeps its sign. -/

def state (d v : Vector I) : State I := (scaled (m.S*m.T) d,scaled m.S v)

variable [Fintype I] [Fintype R]

def stored (d v : Vector I) : ℤ :=
  (∑ i, m.T^2*m.C*m.m2 i*(v i)^2) + ∑ j, 2*m.k j*(m.row d j)^2

def applied (a : Input I) : ℤ := ∑ i, m.T*m.C*(a.F i + a.G i)*a.W i

omit [Fintype I] [Fintype R] in
theorem heatScale_pos : 0 < m.heatScale := mul_pos m.P_pos m.unit

theorem stored_unit (d v : Vector I) :
    m.mesh.square (m.state d v) = (m.stored d v:ℝ)/m.heatScale := by
  rw [Mesh.square,stored]
  push_cast
  rw [add_div,Finset.sum_div,Finset.sum_div]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro i _
    simp only [mesh,state,scaled,heatScale,P]
    push_cast
    have := m.time
    have := m.scale
    have := m.unit
    have := m.volume
    field_simp
    ring
  · apply Finset.sum_congr rfl
    intro j _
    rw [state,m.row_scaled]
    simp only [mesh,heatScale,P]
    push_cast
    ring

omit [Fintype R] in
theorem applied_unit :
    m.h * pairing (m.meanForce a) (m.midV a) = (m.applied a:ℝ)/m.heatScale := by
  rw [pairing,applied]
  push_cast
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [meanForce,midV,scaled,Pi.add_apply,h,heatScale,P]
  push_cast
  have := m.time
  have := m.scale
  have := m.unit
  have := m.volume
  field_simp
  ring

theorem total_heat :
    m.h * m.mesh.power (m.midV a) = ((∑ c, m.heat a.W c : ℤ):ℝ)/m.heatScale := by
  rw [← Mesh.power_split,Finset.mul_sum]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun c _ => m.heat_scaled a.W c

theorem balance :
    m.stored (a.D+a.W) a.nextV - m.stored a.D a.V + 2 * (∑ c, m.heat a.W c) =
    2 * m.applied a + 2 * m.work a := by
  have b := Mesh.Midpoint.balance m.mesh (m.meanForce a) (m.kinematic a)
  dsimp only at b
  rw [m.midpoint_v, mul_assoc 2 m.h,mul_assoc 2 m.h,
    m.total_heat,m.applied_unit,m.residual_work] at b
  have h1 : m.next a = m.state (a.D+a.W) a.nextV := rfl
  have h0 : m.old a = m.state a.D a.V := rfl
  rw [h1,h0,m.stored_unit,m.stored_unit] at b
  have hc : (m.heatScale:ℝ) ≠ 0 := by exact_mod_cast m.heatScale_pos.ne'
  field_simp at b
  exact_mod_cast b

end
end Kasumi.Grid.Integer.Model

#print axioms Kasumi.Grid.Integer.Model.heatScale_pos
#print axioms Kasumi.Grid.Integer.Model.stored_unit
#print axioms Kasumi.Grid.Integer.Model.applied_unit
#print axioms Kasumi.Grid.Integer.Model.total_heat
#print axioms Kasumi.Grid.Integer.Model.balance
