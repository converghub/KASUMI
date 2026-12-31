import grid_incident_sweep
import GeneralShock

/-! Local thermodynamic and velocity data for the prescribed incident rays. -/
noncomputable section

namespace Kasumi.Grid.Incident
open General

theorem pressure_jump (q : ℝ) :
    Drive.pressure q - 1/2 = 2*(q^2 - 1)/3 := by
  unfold Drive.pressure
  ring

namespace Ray
variable (r : Ray)

def strength : Shock.Strength := ⟨r.q,r.incoming⟩
def normal := r.q - r.s
def jump := Drive.pressure r.q - 1/2

/-- Local normal data for one ray. The sample's longitudinal coordinate
is relative to x0. The signed upstream velocity is allowed to point in
either direction. This is not a compatibility condition between rays. -/
theorem local_solution (Y Z t : ℝ) :
    let p := Shock.sample r.strength r.normal Y Z
    let x := Shock.event r.strength r.normal t
    let u := p.field false ()
    let v := p.field true ()
    Solution p ∧ r.front t = r.x0 + x 1 ∧ u.v x 0 = r.normal ∧
      (u.v x 0 + r.s) / Shock.sound (u.ρ x) (p.entropy false () x) = r.q ∧
      Shock.curl u x = ![0,Y,Z] ∧
      Shock.curl v x = ![0,Y/r.strength.R,Z/r.strength.R] ∧
      v.pressure x - u.pressure x = r.jump ∧
      p.shock (Shock.axis t) = Drive.heat r.q ∧
      p.press (Shock.axis t) = r.strength.work := by
  dsimp only
  have hn := Shock.normalized r.strength r.normal Y Z t
  have hr := Shock.rotation r.strength r.normal Y Z t
  refine ⟨Shock.solution _ _ _,?_,?_,?_,hr.1,hr.2,?_,?_,?_⟩
  · rw [(Shock.position r.strength r.normal t).2.1]
    unfold front normal strength
    dsimp
    ring
  · change r.normal - r.strength.Q + r.strength.Q *
      (Shock.profile r.strength Y Z).a (Shock.event r.strength r.normal t) = r.normal
    rw [hn,mul_one,sub_add_cancel]
  · rw [Shock.sample,Shock.upstream,hn,div_one]
    change r.normal - r.strength.Q + r.strength.Q *
      (Shock.profile r.strength Y Z).a (Shock.event r.strength r.normal t) + r.s = r.q
    rw [hn,mul_one,sub_add_cancel,normal,sub_add_cancel]
  · change r.strength.R * r.strength.down - 1 * r.strength.up = _
    rw [Drive.pressure_of_strength,Shock.Strength.up_eq,one_mul]
    rfl
  · rw [Shock.sample,Shock.shock]
    exact (congrArg (r.strength.loss * ·) hn).trans
      ((mul_one _).trans (Drive.heat_of_strength r.strength))
  · rw [Shock.sample,Shock.press]
    exact (congrArg (r.strength.work * ·) hn).trans (mul_one _)

theorem jump_pos : 0 < r.jump := by
  rw [jump,pressure_jump]
  have h : 0 < r.q^2 - 1 := by nlinarith [r.incoming]
  positivity

theorem covered_bounds (t : ℝ) : 0 ≤ r.covered t ∧ r.covered t ≤ r.dx :=
  ⟨le_min r.width.le (le_max_left _ _),min_le_left _ _⟩

/-- The cell-averaged pressure increment for a single ray. -/
def pressure (t : ℝ) := r.covered t / r.dx * r.jump

theorem pressure_bounds (t : ℝ) : 0 ≤ r.pressure t ∧ r.pressure t ≤ r.jump := by
  have h := r.covered_bounds t
  exact ⟨mul_nonneg (div_nonneg h.1 r.width.le) r.jump_pos.le,
    mul_le_of_le_one_left r.jump_pos.le ((div_le_one r.width).mpr h.2)⟩


open Set MeasureTheory

/-- The pressure data used at load knots are cell averages. Behind the
front, i.e. at greater longitudinal coordinates, one adds the full jump. -/
theorem pressure_integral (t : ℝ) :
    r.pressure t = (∫ x in Ico r.a (r.a+r.dx),
      (Ici (r.front t)).indicator (fun _ => r.jump) x) / r.dx := by
  rw [setIntegral_indicator measurableSet_Ici,Ico_inter_Ici,setIntegral_const,
    Real.volume_real_Ico,smul_eq_mul,← min_sub_sub_left,
    add_sub_cancel_left,max_min_distrib_right,max_eq_left r.width.le,
    pressure,covered,max_comm 0]
  ring

end Ray
end Kasumi.Grid.Incident

end

#print axioms Kasumi.Grid.Incident.pressure_jump
#print axioms Kasumi.Grid.Incident.Ray.local_solution
#print axioms Kasumi.Grid.Incident.Ray.jump_pos
#print axioms Kasumi.Grid.Incident.Ray.covered_bounds
#print axioms Kasumi.Grid.Incident.Ray.pressure_bounds
#print axioms Kasumi.Grid.Incident.Ray.pressure_integral
