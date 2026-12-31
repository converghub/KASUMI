import grid_system

namespace Kasumi.Grid.Integer

/-! Exact integer units for the archived reference grid. The index sets need
not be rectangular. A common volume multiplier L and two coefficient scales
keep the row maps and their transposes integral. -/

abbrev Vector (I : Type) := I → ℤ

structure Model (I R : Type) where
  T : ℤ
  C : ℤ
  S : ℤ
  L : ℤ
  m2 : Vector I
  B : R → Vector I
  k : Vector R
  r : Vector R
  channel : R → Fin 4
  time : 0 < T
  scale : 0 < C
  unit : 0 < S
  volume : 0 < L
  positive : ∀ i, 0 < m2 i
  elastic : ∀ j, 0 ≤ k j
  dissipative : ∀ j, 0 ≤ r j

structure Input (I : Type) where
  D : Vector I
  V : Vector I
  W : Vector I
  F : Vector I
  G : Vector I

variable {I R : Type}

namespace Input

def nextV (a : Input I) : Vector I := fun i => 2*a.W i - a.V i

def delta (a : Input I) : Vector I := fun i => 2*(a.W i - a.V i)

def centerD (a : Input I) : Vector I := fun i => 2*a.D i + a.W i

end Input

noncomputable def scaled (d : ℤ) (z : Vector I) : Field I := fun i => (z i:ℝ) / d

namespace Model
variable (m : Model I R)

def P := 2*m.T^2*m.C*m.S*m.L
def loadScale := 2*m.T*m.C*m.S*m.L
def heatScale := m.P*m.S

noncomputable def h : ℝ := 1/m.T

noncomputable def mesh : Mesh I R where
  mass i := (m.m2 i:ℝ)/(2*m.L)
  coeff j i := m.B j i
  spring j := (m.k j:ℝ)/(m.C*m.L)
  drag j := (m.r j:ℝ)/(2*m.T*m.C*m.L)
  channel := m.channel
  positive i := by
    have := m.positive i
    have := m.volume
    positivity
  elastic j := by
    have := m.elastic j
    have := m.scale
    have := m.volume
    positivity
  dissipative j := by
    have := m.dissipative j
    have := m.time
    have := m.scale
    have := m.volume
    positivity

noncomputable def old (a : Input I) : State I :=
  (scaled (m.S*m.T) a.D,scaled m.S a.V)
noncomputable def next (a : Input I) : State I :=
  (scaled (m.S*m.T) (a.D+a.W),scaled m.S a.nextV)
noncomputable def midV (a : Input I) := scaled m.S a.W
noncomputable def change (a : Input I) := scaled m.S a.delta
noncomputable def meanForce (a : Input I) := scaled (2*m.S*m.L) (a.F+a.G)
noncomputable def changeForce (a : Input I) := scaled (m.S*m.L) (a.G-a.F)

variable [Fintype I] [Fintype R]

def row (v : Vector I) : Vector R := fun j => ∑ i, m.B j i * v i
def adj (w : Vector R) : Vector I := fun i => ∑ j, m.B j i * w j

def line0 (a : Input I) : Vector R := fun j =>
  m.k j * m.row a.centerD j + m.r j * m.row a.W j

def line1 (a : Input I) : Vector R := fun j =>
  2*m.k j * m.row a.W j + m.r j * m.row a.delta j

def line2 (a : Input I) : Vector R := fun j =>
  m.k j * m.row a.delta j

def R0 (a : Input I) : Vector I := fun i =>
  m.T^2*m.C*m.m2 i*a.delta i + m.adj (m.line0 a) i - m.T*m.C*(a.F i+a.G i)

def R1 (a : Input I) : Vector I := fun i =>
  m.adj (m.line1 a) i - 2*m.T*m.C*(a.G i-a.F i)

def R2 (a : Input I) : Vector I := m.adj (m.line2 a)

def heat (z : Vector I) (c : Fin 4) :=
  ∑ j, if m.channel j = c then m.r j * (m.row z j)^2 else 0

def work (a : Input I) := ∑ i, m.R0 a i * a.W i

def weighted (z : Vector I) : ℚ :=
  ∑ i, (z i:ℚ)^2 / m.m2 i

def cost (z : Vector I) : ℚ := (2*m.L:ℚ)/(m.P:ℚ)^2 * m.weighted z

omit [Fintype I] [Fintype R] in
theorem step_pos : 0 < m.h := by
  have := m.time
  unfold h
  positivity

omit [Fintype I] [Fintype R] in
theorem P_pos : 0 < m.P := by
  have := m.time
  have := m.scale
  have := m.volume
  have := m.unit
  unfold P
  positivity

end Model
end Kasumi.Grid.Integer

#print axioms Kasumi.Grid.Integer.Model.step_pos
#print axioms Kasumi.Grid.Integer.Model.P_pos
