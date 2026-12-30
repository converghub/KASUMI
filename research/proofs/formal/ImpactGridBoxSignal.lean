import ImpactGridBoxSeparation
import ImpactGridBoxCase

/-!
Every nonzero rational kinetic amplitude produces a transcendental probe.
At zero amplitude the rational shear contribution is returned exactly.
Every legal material case has strictly positive kinetic amplitude.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

variable {U C ν k : ℚ}

theorem forward_affine (ht : 0 < T) (U C ν k : ℚ) (d : Grid) :
    let h := meshStep T d.n
    ∃ q : ℚ, SurveyApp.forwardIncrements T U C ν k d =
      ((-U:ℚ):ℝ) * (cut h*(1-P h^d.n)) + q := by
  obtain ⟨r,hr⟩ := rational_stopped (step_pos ht d) d.steps d.j
  rw [cast_step,gain,Port.ratio,
    div_mul_cancel₀ _ (normalization_pos (cast_pos ht d) d.steps).ne',←sample_update,
    stop_square] at hr
  refine ⟨U*r-drainSum T C ν k d,?_⟩
  rw [←sample_release,elapsed_release,Rat.cast_neg,Rat.cast_sub,Rat.cast_mul,←hr]
  simp only [SurveyApp.forwardIncrements,Relax.factor,eps,Relax.fraction,
    drainSum,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,
    Rat.cast_add,Rat.cast_sub,cast_step]
  ring

theorem zero_forward (T C ν k : ℚ) (d : Grid) :
    SurveyApp.forwardIncrements T (0:ℚ) C ν k d = ((-drainSum T C ν k d:ℚ):ℝ) := by
  simp [SurveyApp.forwardIncrements,drainSum,cast_step]

theorem zero_total (p : ℕ) (ht : 0 < T) (C ν k : ℚ) (d : Grid) :
    total p T 0 C ν k d ht = point (-drainSum T C ν k d) := by
  simp [total,sub,mul,point]

theorem forward_transcendental (ht : 0 < T) (U C ν k : ℚ) (d : Grid) :
    Transcendental ℚ (SurveyApp.forwardIncrements T U C ν k d) ↔ U ≠ 0 := by
  constructor
  · intro h hz
    subst U
    rw [zero_forward] at h
    exact h.irrational.ne_rat _ rfl
  intro h
  obtain ⟨q,hq⟩ := forward_affine ht U C ν k d
  rw [hq,←cast_step]
  exact affine_test (drain_transcendental (step_pos ht d) d.steps) (neg_ne_zero.mpr h) q

theorem output_transcendental {z : Atlas.Rail.AppMaterial.Inputs}
    (e : Atlas.Rail.AppMaterial.Legal z) (d : Grid) :
    Transcendental ℚ (SurveyApp.output e d) := by
  have h : 0 < kinetic z := by
    apply (Rat.cast_pos (K:=ℝ)).mp
    rw [kinetic_eq e,←SurveyApp.kinetic_id e]
    exact pow_pos (SurveyApp.amp_pos e) _
  rw [SurveyApp.closed_output,←kinetic_eq e,←loading_eq e]
  exact (forward_transcendental e.2.2.2.2.2.2.1 _ _ _ _ d).mpr h.ne'

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.forward_affine
#print axioms Kasumi.Impact.Port.GridBox.zero_forward
#print axioms Kasumi.Impact.Port.GridBox.zero_total
#print axioms Kasumi.Impact.Port.GridBox.forward_transcendental
#print axioms Kasumi.Impact.Port.GridBox.output_transcendental
