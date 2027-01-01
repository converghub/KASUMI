import echo_solve
import bath_certificate

noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory
open Kasumi.Bath


open Kasumi.Antiplane

variable {d : Program} {b β r e : ℝ} {g : Profile} {w : History} {u : Flow}

/-- A coupled a posteriori estimate. The trial temperature and rays
need not solve either half of the problem. -/
theorem residual (hb : b ∈ slab) (hβ : β ∈ slab) (hg : Initial b g)
    (h : Run d b β g w u) (z : History) (v : Block)
    (he : dist v (step β (input_cont d z) hg v) ≤ e)
    (hr : ∀ t : slab, |z t - heatIn (input d z) g (safe v) t| ≤ r) :
    let D := 32*(r+12*e)/25
    dist w z ≤ D ∧ Near u (safe v) (D/64 + 2*e) ∧
    ∀ t ∈ slab, |front (signal d w) t-front (signal d z) t| ≤ D/3 ∧
      |shock (signal d w) t-shock (signal d z) t| ≤ 0.07*D ∧
      |power d w t-power d z t| ≤ 0.05*D := by
  have hq := shear_solves d hb hβ hg z
  have hf := response_input hb hβ hg h.rays hq (fun _ ht => input_error d w z ht)
  have hv := reconstruction hb hβ (input_cont d z) hg hq v he
  have he' : 0 ≤ e := dist_nonneg.trans he
  have hr' : 0 ≤ r := (abs_nonneg _).trans (hr ⟨0,le_rfl,zero_le_one⟩)
  have h₁ : dist w z ≤ 7*(dist w z/8)/4 + 12*e + r := by
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro t
    rw [Real.dist_eq,h.closed t]
    refine (abs_sub_le _ (heatIn (input d z) g (safe v) t) _).trans (add_le_add ?_ ?_)
    · exact (abs_sub_le _ (heatIn (input d z) g (shearRun d hb hβ hg z) t) _).trans
        (add_le_add (hf.2 t t.property) (hv.2.1 t t.property).1)
    · rw [abs_sub_comm]
      exact hr t
  have hw : dist w z ≤ 32*(r+12*e)/25 := by linarith only [h₁]
  refine ⟨hw,?_,fun t ht => ⟨(front_error (signal_error d w z) ht).trans
    (by linarith only [hw]), (shock_error (signal_error d w z) ht).trans
    (by linarith only [hw]),(power_error d w z t).trans (by linarith only [hw])⟩⟩
  intro i t ht x hx
  exact (abs_sub_le _ (shearRun d hb hβ hg z i t x) _).trans
    ((add_le_add (hf.1 i t ht x hx) (hv.1 i t ht x hx)).trans (by linarith only [hw]))

end Kasumi.Echo
end
#print axioms Kasumi.Echo.residual
