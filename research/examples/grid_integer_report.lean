import grid_integer_energy
import grid_integer_run

namespace Kasumi.Grid.Integer

/-! A step certificate is indexed by the arrays supplied as output. Thus
the same statement covers abstract integer rows and the values returned by
the sparse evaluator, rather than only a recomputation on dense data. -/

noncomputable section

namespace Model
variable {I R : Type} [Fintype I] [Fintype R] (m : Model I R) (a : Input I)

structure Report (d v z0 z1 z2 : Vector I) (q s : Vector (Fin 4)) (u : ℤ) : Prop where
  state_eq : m.state d v = m.next a
  kinematic : Kinematic m.h (m.old a) (m.state d v)
  midpoint_v : midpoint (m.old a).2 (m.state d v).2 = m.midV a
  change_v : (m.state d v).2 - (m.old a).2 = m.change a
  residual_zero :
    m.mesh.residual m.h (m.meanForce a) (m.old a) (m.state d v) = scaled m.P z0
  residual_one :
    m.h • (m.mesh.load (m.h • m.midV a) (m.change a) - m.changeForce a) = scaled m.P z1
  residual_two : (m.h^2/2) • m.mesh.load (m.change a) 0 = scaled m.P z2
  dual_zero :
    m.mesh.dual (m.mesh.residual m.h (m.meanForce a) (m.old a) (m.state d v))^2 =
    (m.cost z0:ℝ)
  dual_one :
    m.mesh.dual (m.h • (m.mesh.load (m.h • m.midV a) (m.change a) - m.changeForce a))^2 =
    (m.cost z1:ℝ)
  dual_two : m.mesh.dual ((m.h^2/2) • m.mesh.load (m.change a) 0)^2 = (m.cost z2:ℝ)
  heat : ∀ c, m.h * m.mesh.heat c (m.midV a) = (q c:ℝ) / m.heatScale
  slope : ∀ c, m.h * m.mesh.heat c (m.change a) = (s c:ℝ) / m.heatScale
  work :
    pairing (m.mesh.residual m.h (m.meanForce a) (m.old a) (m.state d v)) (m.midV a) =
    (u:ℝ) / m.heatScale
  balance :
    m.stored d v - m.stored a.D a.V + 2 * (∑ c, q c) = 2 * m.applied a + 2 * u

theorem report : m.Report a (a.D + a.W) a.nextV (m.R0 a) (m.R1 a) (m.R2 a)
    (m.heat a.W) (m.heat a.delta) (m.work a) where
  state_eq := rfl
  kinematic := m.kinematic a
  midpoint_v := m.midpoint_v a
  change_v := m.change_v a
  residual_zero := m.residual_zero a
  residual_one := m.residual_one a
  residual_two := m.residual_two a
  dual_zero := by
    rw [show m.state (a.D+a.W) a.nextV = m.next a from rfl,m.residual_zero,m.dual_scaled_sq]
  dual_one := by rw [m.residual_one,m.dual_scaled_sq]
  dual_two := by rw [m.residual_two,m.dual_scaled_sq]
  heat := m.heat_scaled a.W
  slope := m.heat_scaled a.delta
  work := m.residual_work a
  balance := m.balance a

end Model

namespace Sparse.Model
variable (m : Model) (hc : m.check = true) (a : Input)

def Measures (o : Output) : Prop :=
  (m.dense hc).Report (m.data a) (vector m.m2.size o.D) (vector m.m2.size o.V)
    (vector m.m2.size o.R0) (vector m.m2.size o.R1) (vector m.m2.size o.R2)
    (vector 4 o.heat) (vector 4 o.slope) o.work

theorem run_measures : m.Measures hc a (m.run a) := by
  rw [Measures,m.nextD_eq,m.nextV_eq,m.R0_eq hc,m.R1_eq hc,m.R2_eq hc,m.heat_eq hc,
    m.slope_eq hc,m.work_eq hc]
  exact (m.dense hc).report (m.data a)

end Sparse.Model

end
end Kasumi.Grid.Integer

#print axioms Kasumi.Grid.Integer.Model.report
#print axioms Kasumi.Grid.Integer.Sparse.Model.run_measures
