import shear_balance
import shear_hermite
import shear_bound
import shear_solution

/-! Integrated errors from one uniform pulse error, with no comparison
solution needed to evaluate the radii on the Hermite grid. -/
noncomputable section
namespace Kasumi.Antiplane
open Set MeasureTheory

variable {p t e : ℝ} {f g : ℝ → ℝ} {N : ℕ}

theorem close_data (hn : 0 < N) : Close (interp N) unitPulse ((1/(N:ℝ))^4) :=
  ⟨interp_support hn,pulse_support,fun q => (interp_error hn q).1,pulse_bounds,
    fun q => (interp_error hn q).2⟩

theorem heat_stability (hp : p ∈ Ioo 1 1.3) (hc : Close f g e)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (ht : t ∈ Icc 0 1) :
    |resistance (wave p f) t - resistance (wave p g) t| ≤ 20*e ∧
    |fluidHeat (wave p f) t - fluidHeat (wave p g) t| ≤ 16*e ∧
    |solidHeat (wave p f) t - solidHeat (wave p g) t| ≤ 4*e ∧
    |friction p (wave p f) t - friction p (wave p g) t| ≤ 12*e := by
  have a := (solve_wave hp hf hc.support₁).1
  have b := (solve_wave hp hg hc.support₂).1
  have hr (r : ℝ) (h : r ∈ Icc 0 t) := rates hp hc (t := r) ⟨h.1,h.2.trans ht.2⟩
  have he : t*e ≤ e := mul_le_of_le_one_left ((abs_nonneg _).trans (hc.diff 0)) ht.2
  refine ⟨?_,?_,?_,?_⟩
  · have hu := work_error (e := 32*e) (l := -0.5) (r := 0) (by norm_num) ht.1
      (drag_box a.water.vel 4 _ _ ht.2) (drag_box b.water.vel 4 _ _ ht.2)
      (fun r h X _ => (hr r h X).1)
    have hv := work_error (e := 4*e) zero_le_one ht.1
      (drag_box a.solid.vel 2 _ _ ht.2) (drag_box b.solid.vel 2 _ _ ht.2)
      (fun r h X _ => (hr r h X).2.2.1)
    unfold resistance
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add hu hv).trans (by linarith only [he]))
  · refine (work_error (e := 32*e) (l := -0.5) (r := 0) (by norm_num) ht.1
      (relax_box a.water.stress (1/4) _ _ ht.2) (relax_box b.water.stress (1/4) _ _ ht.2)
      (fun r h X _ => (hr r h X).2.1)).trans ?_
    linarith only [he]
  · refine (work_error (e := 4*e) zero_le_one ht.1
      (relax_box a.solid.stress 2 _ _ ht.2) (relax_box b.solid.stress 2 _ _ ht.2)
      (fun r h X _ => (hr r h X).2.2.2.1)).trans ?_
    linarith only [he]
  · refine (integral_error (e := 12*e) ht.1 ((slip_cont a).intervalIntegrable _ _)
      ((slip_cont b).intervalIntegrable _ _) (fun r h => (hr r h 0).2.2.2.2)).trans ?_
    linarith only [he]

theorem grid_heats (hp : p ∈ Ioo 1 1.3) (hn : 0 < N) (ht : t ∈ Icc 0 1) :
    |resistance (wave p (interp N)) t - resistance (wave p unitPulse) t| ≤ 20*(1/(N:ℝ))^4 ∧
    |fluidHeat (wave p (interp N)) t - fluidHeat (wave p unitPulse) t| ≤ 16*(1/(N:ℝ))^4 ∧
    |solidHeat (wave p (interp N)) t - solidHeat (wave p unitPulse) t| ≤ 4*(1/(N:ℝ))^4 ∧
    |friction p (wave p (interp N)) t - friction p (wave p unitPulse) t| ≤ 12*(1/(N:ℝ))^4 :=
  heat_stability hp (close_data hn) (interp_smooth N) pulse_smooth ht

theorem grid_displacements (hp : p ∈ Ioo 1 1.3) (hn : 0 < N) (ht : t ∈ Icc 0 1) (X : ℝ) :
    |(∫ r in (0:ℝ)..t, vf p (interp N) r X) -
      ∫ r in (0:ℝ)..t, vf p unitPulse r X| ≤ t*(2*(1/(N:ℝ))^4) ∧
    |(∫ r in (0:ℝ)..t, vs p (interp N) r X) -
      ∫ r in (0:ℝ)..t, vs p unitPulse r X| ≤ t*(1/(N:ℝ))^4 ∧
    |(∫ r in (0:ℝ)..t, vf p (interp N) r 0 - vs p (interp N) r 0) -
      ∫ r in (0:ℝ)..t, vf p unitPulse r 0 - vs p unitPulse r 0| ≤ t*(2*(1/(N:ℝ))^4) := by
  have hc := close_data hn
  have a := (solve_wave hp (interp_smooth N) hc.support₁).1
  have b := (solve_wave hp pulse_smooth hc.support₂).1
  have he (r : ℝ) (h : r ∈ Icc 0 t) :=
    wave_diff hp hc.support₁ hc.support₂ hc.diff (t := r) ⟨h.1,h.2.trans ht.2⟩ X
  refine ⟨?_,?_,?_⟩
  · simpa only [sub_zero,wave] using integral_error (e := 2*(1/(N:ℝ))^4) ht.1
      ((time_cont a.water.vel X).intervalIntegrable _ _)
      ((time_cont b.water.vel X).intervalIntegrable _ _) (fun r h => (he r h).1)
  · simpa only [sub_zero,wave] using integral_error (e := (1/(N:ℝ))^4) ht.1
      ((time_cont a.solid.vel X).intervalIntegrable _ _)
      ((time_cont b.solid.vel X).intervalIntegrable _ _) (fun r h => (he r h).2.2.1)
  · simpa only [sub_zero,wave] using integral_error (e := 2*(1/(N:ℝ))^4) ht.1
      (((time_cont a.water.vel 0).sub (time_cont a.solid.vel 0)).intervalIntegrable _ _)
      (((time_cont b.water.vel 0).sub (time_cont b.solid.vel 0)).intervalIntegrable _ _)
      (fun r h => (he r h).2.2.2.2)

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.close_data
#print axioms Kasumi.Antiplane.heat_stability
#print axioms Kasumi.Antiplane.grid_heats
#print axioms Kasumi.Antiplane.grid_displacements
