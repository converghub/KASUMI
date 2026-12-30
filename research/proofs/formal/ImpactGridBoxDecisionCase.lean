import ImpactGridBoxDecision

/-!
The equality cases are exactly the frozen gain and a zero-amplitude
rational probe. Legal material outputs never tie a rational threshold.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

theorem order_eq_iff (r : Request) (o : Reading) (q : ℚ) :
    (resolve r o q).order = .eq ↔ reading r o = (q:ℝ) := by
  have h := resolve_correct r o q
  cases he : (resolve r o q).order <;> rw [he] at h
  · exact iff_of_false (by decide) (ne_of_lt h)
  · exact iff_of_true rfl h
  exact iff_of_false (by decide) (ne_of_gt h)

theorem ties (r : Request) (o : Reading) (q : ℚ) :
    (resolve r o q).order = .eq ↔
      (o = .gain ∧ r.grid.j = 0 ∧ q = 0) ∨
      (o = .probe ∧ r.U = 0 ∧ q = -drainSum r.T r.C r.ν r.k r.grid) := by
  have h := mesh_separated r.positive r.grid
  rw [order_eq_iff]
  cases o <;> simp only [reading]
  · simp [h.cut.irrational.ne_rat q]
  · simp [h.exact.irrational.ne_rat q]
  · rcases Nat.eq_zero_or_pos r.grid.j with hj|hj
    · rw [h.frozen hj]
      simp [hj,eq_comm]
      rw [eq_comm]
      norm_cast
    simp [hj.ne',(h.gain hj).irrational.ne_rat q]
  · simp [h.speed.irrational.ne_rat q]
  · simp [h.damping.irrational.ne_rat q]
  · simp [h.net.irrational.ne_rat q]
  by_cases hu : r.U = 0
  · rw [hu,zero_forward]
    simp [eq_comm]
    norm_cast
  have he := (forward_transcendental r.positive r.U r.C r.ν r.k r.grid).mpr hu
  simp [hu,he.irrational.ne_rat q]

variable {z : Atlas.Rail.AppMaterial.Inputs} (e : Atlas.Rail.AppMaterial.Legal z)
  (hu : z.duration ≤ 100)

def materialRequest (d : Grid) : Request :=
  ⟨z.duration,kinetic z,loading z,z.nu,z.stiffness,d,e.2.2.2.2.2.2.1,hu⟩

theorem material_reading (d : Grid) : reading (materialRequest e hu d) .probe =
    SurveyApp.output e d := by
  rw [SurveyApp.closed_output,←kinetic_eq e,←loading_eq e]
  rfl

theorem material_comparison (d : Grid) (q : ℚ) :
    let v := (resolve (materialRequest e hu d) .probe q).order
    Compares (SurveyApp.output e d) q v ∧ v ≠ .eq := by
  have h := resolve_correct (materialRequest e hu d) .probe q
  rw [material_reading] at h
  refine ⟨h,fun hv => ?_⟩
  have he := (order_eq_iff _ _ _).mp hv
  rw [material_reading] at he
  exact (output_transcendental e d).irrational.ne_rat q he

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.order_eq_iff
#print axioms Kasumi.Impact.Port.GridBox.ties
#print axioms Kasumi.Impact.Port.GridBox.material_reading
#print axioms Kasumi.Impact.Port.GridBox.material_comparison
