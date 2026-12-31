import ImpactRelaxErrors
import ImpactRelaxStop

/-! Run the inexact solve on any impact window. Both numerical errors
are strictly negative at every positive step count, yet converge to zero
with a certified 1/N rate. No tube smallness condition enters this bound. -/
noncomputable section
namespace Kasumi.Impact.Relax
open CompareFV FaceHeat

variable (d : Film.Setup) {S : Stack} (p : Window S) {N : ℕ}

def run (N : ℕ) := stopped (initial d p) (step p N) (fraction (step p N))

theorem run_path (hn : 0 < N) : Admissible (initial d p) (run d p N) N := by
  have hh := step_pos p hn
  obtain ⟨hp,hq,_⟩ := fraction_bounds hh
  exact admissible_stop (initial_pos d p) hh hp.le hq.le N

theorem run_residual (hn : 0 < N) (i : ℕ) :
    0 < observed (step p N) (run d p N) i ∧
    observed (step p N) (run d p N) i ≤ initial d p * step p N * step p N := by
  have hu := initial_pos d p
  have hh := step_pos p hn
  obtain ⟨hp,hq,hr⟩ := fraction_bounds hh
  obtain ⟨ha,hb⟩ := stopped_bounds hu hh hp.le hq.le i
  rw [observed,run,residual_stop _ hh]
  refine ⟨mul_pos (mul_pos hp hh) ha,?_⟩
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hr hh.le) hb ha.le
    (mul_nonneg hh.le hh.le)).trans_eq (by ring)

theorem run_lag (hn : 0 < N) :
    be (initial d p) (step p N) N < run d p N N ∧ run d p N N < initial d p := by
  have hu := initial_pos d p
  have hh := step_pos p hn
  obtain ⟨hp,hq,_⟩ := fraction_bounds hh
  have hf : factor (step p N) (fraction (step p N)) < 1 := by
    rw [factor,div_lt_one (by positivity : 0 < 1 + step p N)]
    exact add_lt_add_left (mul_lt_of_lt_one_left hh hq) _
  exact ⟨stopped_lag hu hh hp hn,
    mul_lt_of_lt_one_right hu (pow_lt_one₀ (factor_bound hh hp.le hq.le).1.le hf hn.ne')⟩

theorem iteration_run (ho : S.Oriented) (hn : 0 < N) :
    let u := initial d p
    let h := step p N
    let x := split d p N (run d p N)
    (-2*u^2*h) ≤ x 7 ∧ x 7 < 0 := by
  intro u h x
  have hu := initial_pos d p
  have hh := step_pos p hn
  have hw := run_path d p hn
  have hc : Capped h (u*h) (run d p N) N := by
    intro i _
    obtain ⟨hp,hq⟩ := run_residual d p hn i
    rw [abs_of_pos hp]
    exact hq
  have hb := (abs_le.mp (simple_heat hu hh (mul_pos hu hh).le hw hc)).1
  have hs := pow_lt_pow_left₀ (run_lag d p hn).1 (be_pos hu hh N).le (by decide : 2 ≠ 0)
  rw [show x 7 = _ from (signed d p ho hn hw).2.2.1]
  exact ⟨by unfold u h; linarith only [hb],sub_neg.mpr hs⟩

theorem run_accuracy (ho : S.Oriented) (hn : 0 < N) :
    let u := initial d p
    let inc := increment (track u (run d p N)) N
    0 < inc ∧ inc < Film.dragTotal d p ∧
    Film.dragTotal d p - inc ≤ 3*u^2 * Film.elapsed p / N := by
  intro u inc
  have hw := run_path d p hn
  have hs := (signed d p ho hn hw).2.2.2
  obtain ⟨ht,ht'⟩ := time_interval d p ho hn hw
  obtain ⟨hi,hi'⟩ := iteration_run d p ho hn
  have hp := (be_pos (initial_pos d p) (step_pos p hn) N).trans (run_lag d p hn).1
  refine ⟨?_,?_,?_⟩
  · unfold inc u
    rw [increment_eq hw]
    exact sub_pos.mpr (pow_lt_pow_left₀ (run_lag d p hn).2 hp.le (by decide))
  · unfold inc u
    linarith only [ht',hi',hs]
  have eq : 3*u^2 * Film.elapsed p / N = 3*(initial d p)^2 * step p N := by
    rw [step,mul_div_assoc]
  rw [eq]
  unfold inc u
  linarith only [ht,hi,hs]

end Kasumi.Impact.Relax
#print axioms Kasumi.Impact.Relax.run_path
#print axioms Kasumi.Impact.Relax.run_residual
#print axioms Kasumi.Impact.Relax.run_lag
#print axioms Kasumi.Impact.Relax.iteration_run
#print axioms Kasumi.Impact.Relax.run_accuracy
