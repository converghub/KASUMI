import grid_incident_integer

/-! Cell-average pressure knots and the time-midpoint gas-cell sampler. -/
noncomputable section

namespace Kasumi.Grid.Incident
variable {g : Units}

namespace Column
variable (c : Column g)

theorem scaled_jump : (c.jump : ℝ) = 3 * g.V * c.ray.jump := by
  rw [jump,Units.V,Ray.jump,pressure_jump]
  have hr := g.rpos.ne'
  change _ = _ * (2 * (((c.q : ℝ) / g.R)^2 - 1)/3)
  push_cast
  field_simp
  ring

theorem pressure_scaled (k : ℤ) :
    (↑(c.covered k * c.jump) : ℝ) / (12 * g.scale) =
      (g.V : ℝ) * c.ray.pressure (g.time k) / 4 := by
  rw [Int.cast_mul,c.covered_at,c.scaled_jump,Ray.pressure]
  have hn := g.npos.ne'
  have hs : (g.scale : ℝ) ≠ 0 := (Int.cast_pos.mpr g.scale_pos).ne'
  rw [show c.ray.dx = 1 / (g.n : ℝ) by rfl]
  field_simp
  ring

end Column

namespace Quadrature
variable (v : Fin 4 → Column g)

/-- Four subrays per gas cell. The centre rule repeats the same ray
on all four quadrants, changing neither the denominator nor the scale. -/
def pressure (k : ℤ) :=
  (∑ j, (v j).covered k * (v j).jump) / (12 * g.scale)

def exact (k : ℤ) :=
  (∑ j, (v j).ray.pressure (g.time k)) / 4

theorem pressure_eq (k : ℤ) :
    pressure v k = ⌊(g.V : ℝ) * exact v k⌋ := by
  have hd : 0 < 12 * g.scale := mul_pos (by norm_num) g.scale_pos
  rw [pressure,← floor_division _ hd,exact,Int.cast_sum,Int.cast_mul,Int.cast_ofNat,
    ← mul_div_assoc,Finset.mul_sum,Finset.sum_div,Finset.sum_div]
  exact congrArg Int.floor (Finset.sum_congr rfl fun j _ => (v j).pressure_scaled k)

theorem enclosure (k : ℤ) :
    0 ≤ pressure v k ∧ (pressure v k : ℝ) / g.V ≤ exact v k ∧
    exact v k < (pressure v k : ℝ) / g.V + 1 / g.V := by
  have h : 0 < (g.V : ℝ) := Int.cast_pos.mpr g.vpos
  have he : 0 ≤ exact v k := div_nonneg
    (Finset.sum_nonneg fun j _ => ((v j).ray.pressure_bounds (g.time k)).1) (by norm_num)
  rw [pressure_eq,div_le_iff₀ h,← add_div,lt_div_iff₀ h,mul_comm (exact v k)]
  exact ⟨Int.floor_nonneg.mpr (mul_nonneg h.le he),Int.floor_le _,Int.lt_floor_add_one _⟩

theorem center (c : Column g) (k : ℤ) :
    pressure (fun _ => c) k = (c.covered k * c.jump * 4) / (12 * g.scale) ∧
    exact (fun _ => c) k = c.ray.pressure (g.time k) := by
  rw [pressure,exact,Fin.sum_univ_four,Fin.sum_univ_four]
  constructor
  · congr 1
    ring
  · ring

end Quadrature
end Kasumi.Grid.Incident

namespace Kasumi.Grid.Incident.Column
open Set
variable {g : Units} (c : Column g)

/-- The cell index computed by integer division agrees with the half-open
spatial convention, including exact hits on cell faces. -/
theorem sample_index (k : ℤ) :
    c.sampleIndex k = ⌊(g.n : ℝ) * c.ray.front (g.midTime k)⌋ := by
  have h : 0 < 2 * g.scale := mul_pos (by norm_num) g.scale_pos
  rw [sampleIndex,← floor_division _ h]
  have hr := g.rpos.ne'
  have ht := g.tpos.ne'
  congr 1
  simp only [front,Units.scale,Ray.front,ray,Units.midTime]
  push_cast
  field_simp
  ring

theorem hit (k : ℤ) :
    c.sampleIndex k = c.i ↔ c.ray.front (g.midTime k) ∈ Ico c.ray.a (c.ray.a + c.ray.dx) := by
  rw [c.sample_index,Int.floor_eq_iff,mem_Ico]
  change _ ↔ (c.i : ℝ)/g.n ≤ _ ∧ _ < (c.i : ℝ)/g.n + 1/(g.n : ℝ)
  rw [← add_div,div_le_iff₀ g.npos,lt_div_iff₀ g.npos,mul_comm (g.n : ℝ)]

def active (k : ℤ) : ℤ := if c.sampleIndex k = c.i then 1 else 0
def exactSample (k : ℤ) := c.ray.w * c.ray.striking (g.midTime k) / g.T

theorem sample_eq (k : ℤ) :
    c.sample k = ⌊g.D * c.ray.striking (g.midTime k)⌋ := by
  rw [sample,Ray.striking]
  by_cases h : c.sampleIndex k = c.i
  · rw [if_pos h,indicator_of_mem ((c.hit k).mp h),c.rate_eq]
    rfl
  · rw [if_neg h,indicator_of_not_mem (mt (c.hit k).mpr h),mul_zero,Int.floor_zero]

theorem sample_nonneg (k : ℤ) : 0 ≤ c.sample k := by
  rw [sample,c.rate_eq,Ray.rate]
  split
  · exact Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Drive.heat_nonneg c.ray.incoming.le))
  · exact le_rfl

theorem sample_bound (k : ℤ) :
    (c.sample k : ℝ) ≤ g.D * c.ray.striking (g.midTime k) ∧
    g.D * c.ray.striking (g.midTime k) ≤ (c.sample k : ℝ) + c.active k := by
  refine ⟨by rw [c.sample_eq]; exact Int.floor_le _,?_⟩
  rw [active]
  by_cases h : c.sampleIndex k = c.i
  · rw [if_pos h,Int.cast_one,c.sample_eq]
    exact (Int.lt_floor_add_one _).le
  · rw [if_neg h,sample,if_neg h,Ray.striking,indicator_of_not_mem (mt (c.hit k).mpr h)]
    simp

theorem sample_enclose (k : ℤ) :
    (c.sample k : ℝ) / g.sampleDen ≤ c.exactSample k ∧
    c.exactSample k ≤ (↑(c.sample k + c.active k) : ℝ) / g.sampleDen := by
  have h : 0 < (g.sampleDen : ℝ) := by
    rw [Units.sampleDen,Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_natCast,
        Int.cast_ofNat,Int.cast_pow]
    exact mul_pos (mul_pos (mul_pos (by norm_num) g.dpos) g.tpos) (sq_pos_of_pos g.npos)
  have e : c.exactSample k * g.sampleDen = g.D * c.ray.striking (g.midTime k) := by
    rw [exactSample,Units.sampleDen,show c.ray.w = 1 / (4 * (g.n : ℝ)^2) by rfl]
    have hn := g.npos.ne'
    have ht := g.tpos.ne'
    push_cast
    field_simp
    ring
  rw [div_le_iff₀ h,le_div_iff₀ h,e,Int.cast_add]
  exact c.sample_bound k

end Kasumi.Grid.Incident.Column

end

#print axioms Kasumi.Grid.Incident.Column.scaled_jump
#print axioms Kasumi.Grid.Incident.Column.pressure_scaled
#print axioms Kasumi.Grid.Incident.Quadrature.pressure_eq
#print axioms Kasumi.Grid.Incident.Quadrature.enclosure
#print axioms Kasumi.Grid.Incident.Quadrature.center
#print axioms Kasumi.Grid.Incident.Column.sample_index
#print axioms Kasumi.Grid.Incident.Column.hit
#print axioms Kasumi.Grid.Incident.Column.sample_eq
#print axioms Kasumi.Grid.Incident.Column.sample_nonneg
#print axioms Kasumi.Grid.Incident.Column.sample_bound
#print axioms Kasumi.Grid.Incident.Column.sample_enclose
