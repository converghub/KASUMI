import grid_incident_ray

/-! Exact integer rays. The swept length is scaled by n * R * T, and the transverse area is 1 / (4*n^2). -/
noncomputable section

namespace Kasumi.Grid.Incident

/-- All scales are positive. The solver uses R = 4096, D = 2^36 and
B = 256, so that V = 2^32. T is the reciprocal step size. -/
structure Units where
  n : ℤ
  T : ℤ
  R : ℤ
  B : ℤ
  D : ℕ
  cells : 0 < n
  ticks : 0 < T
  rays : 0 < R
  factor : 0 < B
  doses : 0 < D

/-- Column data are the signed integer numerators. The cell at index i
is [i/n,(i+1)/n). Only gas cells appear in the sum. -/
structure Column (g : Units) where
  i : ℤ
  x0 : ℤ
  s : ℤ
  q : ℤ
  moves : 0 < s
  incoming : g.R < q

theorem floor_division (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ⌊(a : ℝ) / b⌋ = a / b := by
  have h : 0 < (b : ℝ) := by exact_mod_cast hb
  rw [Int.floor_eq_iff,le_div_iff₀ h,div_lt_iff₀ h]
  constructor
  · exact_mod_cast Int.ediv_mul_le a hb.ne'
  · exact_mod_cast (Int.ediv_lt_iff_lt_mul hb).mp (lt_add_one (a/b))

namespace Units
variable (g : Units)

def V := g.B * g.R^2
def scale := g.R * g.T
def denominator := 4 * g.scale * (g.D : ℤ) * g.n^3
def sampleDen := 4 * (g.D : ℤ) * g.T * g.n^2
def time (k : ℤ) := (k : ℝ) / g.T
def midTime (k : ℤ) := ((k : ℝ) + 1/2) / g.T

theorem npos : 0 < (g.n : ℝ) := Int.cast_pos.mpr g.cells
theorem rpos : 0 < (g.R : ℝ) := Int.cast_pos.mpr g.rays
theorem tpos : 0 < (g.T : ℝ) := Int.cast_pos.mpr g.ticks
theorem dpos : 0 < (g.D : ℝ) := Nat.cast_pos.mpr g.doses
theorem scale_pos : 0 < g.scale := mul_pos g.rays g.ticks
theorem vpos : 0 < g.V := mul_pos g.factor (sq_pos_of_pos g.rays)

theorem time_nonneg {k : ℤ} (hk : 0 ≤ k) : 0 ≤ g.time k :=
  div_nonneg (Int.cast_nonneg.mpr hk) g.tpos.le

end Units

namespace Column
variable {g : Units} (c : Column g)

def front (k : ℤ) := c.x0 * g.T - c.s * k

def covered (k : ℤ) :=
  min g.scale (max 0 ((c.i + 1) * g.scale - g.n * c.front k))

def exposed (k : ℤ) := c.covered k - c.covered 0

def jump := 2 * (c.q^2 - g.R^2) * g.B

def numerator := 2 * (c.q^2 - g.R^2)^3 * (g.D : ℤ)
def divisor := 9 * c.q * g.R^2 * (c.q^2 + 2 * g.R^2)
def rate := c.numerator / (c.divisor * g.R)
def dose := c.numerator / (c.divisor * c.s)

def sampleIndex (k : ℤ) := g.n * (2 * c.front k - c.s) / (2 * g.scale)
def sample (k : ℤ) := if c.sampleIndex k = c.i then c.rate else 0

def ray : Ray where
  a := (c.i : ℝ)/g.n
  dx := 1/(g.n : ℝ)
  w := 1/(4*(g.n : ℝ)^2)
  x0 := (c.x0 : ℝ)/g.R
  s := (c.s : ℝ)/g.R
  q := (c.q : ℝ)/g.R
  width := one_div_pos.mpr g.npos
  area := by positivity
  moving := div_pos (Int.cast_pos.mpr c.moves) g.rpos
  incoming := (one_lt_div g.rpos).mpr (Int.cast_lt.mpr c.incoming)

theorem divisor_pos : 0 < c.divisor := by
  have hr := g.rays
  have hq := hr.trans c.incoming
  unfold divisor
  positivity

theorem front_at (k : ℤ) :
    (c.front k : ℝ) = (g.scale : ℝ) * c.ray.front (g.time k) := by
  have hr := g.rpos.ne'
  have ht := g.tpos.ne'
  simp only [front,Units.scale,Ray.front,ray,Units.time]
  push_cast
  field_simp
  ring

theorem covered_at (k : ℤ) :
    (c.covered k : ℝ) = (g.scale : ℝ) * g.n * c.ray.covered (g.time k) := by
  have hn := g.npos.ne'
  have hp : 0 ≤ (g.scale : ℝ) * g.n := mul_nonneg (Int.cast_nonneg.mpr g.scale_pos.le) g.npos.le
  rw [covered,Int.cast_min,Int.cast_max,Int.cast_sub,Int.cast_zero,
    Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_mul,c.front_at,Ray.covered,
    mul_min_of_nonneg _ _ hp,mul_max_of_nonneg _ _ hp,mul_zero]
  congr 1
  · change _ = (g.scale : ℝ) * g.n * (1/g.n)
    field_simp
  · congr 1
    change _ = (g.scale : ℝ) * g.n * ((c.i : ℝ)/g.n + 1/g.n - c.ray.front (g.time k))
    field_simp
    ring

theorem exposed_at (k : ℤ) :
    (c.exposed k : ℝ) = (g.scale : ℝ) * g.n *
      (c.ray.covered (g.time k) - c.ray.covered 0) := by
  rw [exposed,Int.cast_sub,c.covered_at,c.covered_at,← mul_sub]
  simp [Units.time]

end Column
end Kasumi.Grid.Incident

namespace Kasumi.Grid.Incident.Column
variable {g : Units} (c : Column g)

/-- The decimal-free integers implement the floor of the ideal normal
heat flux and of its quotient by the speed to the left. -/
theorem scaled_heat :
    g.D * Drive.heat c.ray.q = (c.numerator : ℝ) / (c.divisor * (g.R : ℝ)) := by
  have hr := g.rpos.ne'
  have hq : 0 < (c.q : ℝ) := Int.cast_pos.mpr (g.rays.trans c.incoming)
  unfold numerator divisor Drive.heat
  change _ * (2*(((c.q : ℝ)/g.R)^2-1)^3 /
    (9*((c.q : ℝ)/g.R)*(((c.q : ℝ)/g.R)^2+2))) = _
  push_cast
  field_simp
  ring

theorem rate_eq : c.rate = c.ray.rate g.D := by
  rw [rate,Ray.rate,c.scaled_heat,← floor_division _ (mul_pos c.divisor_pos g.rays),
      Int.cast_mul]

theorem dose_eq : c.dose = c.ray.dose g.D := by
  rw [dose,Ray.dose,← mul_div_assoc,c.scaled_heat,
      ← floor_division _ (mul_pos c.divisor_pos c.moves),Int.cast_mul]
  have hr := g.rpos.ne'
  have hs : 0 < (c.s : ℝ) := Int.cast_pos.mpr c.moves
  have hd : 0 < (c.divisor : ℝ) := Int.cast_pos.mpr c.divisor_pos
  congr 1
  change _ = _ / ((c.s : ℝ)/g.R)
  field_simp
  ring

theorem exact_lower (k : ℤ) :
    (↑(c.exposed k * c.dose) : ℝ) / g.denominator = c.ray.lower g.D (g.time k) := by
  rw [Int.cast_mul,c.exposed_at,c.dose_eq,Units.denominator,Ray.lower,Ray.swept]
  have hn := g.npos.ne'
  have hd := g.dpos.ne'
  have hr : (g.scale : ℝ) ≠ 0 := (Int.cast_pos.mpr g.scale_pos).ne'
  rw [show c.ray.w = 1 / (4 * (g.n : ℝ)^2) by rfl]
  push_cast
  field_simp
  ring

theorem exact_slack (k : ℤ) :
    (↑(c.exposed k) : ℝ) / g.denominator = c.ray.slack g.D (g.time k) := by
  rw [c.exposed_at,Units.denominator,Ray.slack,Ray.swept]
  have hn := g.npos.ne'
  have hd := g.dpos.ne'
  have hr : (g.scale : ℝ) ≠ 0 := (Int.cast_pos.mpr g.scale_pos).ne'
  rw [show c.ray.w = 1 / (4 * (g.n : ℝ)^2) by rfl]
  push_cast
  field_simp
  ring

end Kasumi.Grid.Incident.Column

end

#print axioms Kasumi.Grid.Incident.floor_division
#print axioms Kasumi.Grid.Incident.Units.npos
#print axioms Kasumi.Grid.Incident.Units.rpos
#print axioms Kasumi.Grid.Incident.Units.tpos
#print axioms Kasumi.Grid.Incident.Units.dpos
#print axioms Kasumi.Grid.Incident.Units.scale_pos
#print axioms Kasumi.Grid.Incident.Units.vpos
#print axioms Kasumi.Grid.Incident.Units.time_nonneg
#print axioms Kasumi.Grid.Incident.Column.divisor_pos
#print axioms Kasumi.Grid.Incident.Column.front_at
#print axioms Kasumi.Grid.Incident.Column.covered_at
#print axioms Kasumi.Grid.Incident.Column.exposed_at
#print axioms Kasumi.Grid.Incident.Column.scaled_heat
#print axioms Kasumi.Grid.Incident.Column.rate_eq
#print axioms Kasumi.Grid.Incident.Column.dose_eq
#print axioms Kasumi.Grid.Incident.Column.exact_lower
#print axioms Kasumi.Grid.Incident.Column.exact_slack
