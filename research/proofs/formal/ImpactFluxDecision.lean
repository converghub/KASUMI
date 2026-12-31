import ImpactFluxSource

/-! Measurement status is checked against unrounded rational endpoints. A measurement inside a nontrivial outer interval receives no compatibility assertion. -/
namespace Kasumi.Impact.CubicFlux.Certificate
open Set

variable {α w t q : ℚ} {n : ℕ}


inductive Test where
  | unchecked
  | compatible (heat : ℚ)
  | excluded (heat : ℚ)
  | undetermined (heat : ℚ)

def test (s : Source) (w : ℚ) (n : ℕ) : Test → Bool
  | .unchecked => true
  | .compatible q =>
    decide (0 ≤ score (lo (parameter s) w n) (q/s.B) ∧
            score (hi (parameter s) w n) (q/s.B) ≤ 0)
  | .excluded q =>
    decide (0 < score (lo (parameter s) w n) (q/s.B) ∨
            score (hi (parameter s) w n) (q/s.B) < 0)
  | .undetermined q =>
    decide (score (lo (parameter s) w n) (q/s.B) ≤ 0 ∧
            0 ≤ score (hi (parameter s) w n) (q/s.B))

def means (s : Source) (w : ℚ) (n : ℕ) (heat : ℝ) : Test → Prop
  | .unchecked => True
  | .compatible q => heat = q
  | .excluded q => heat ≠ q
  | .undetermined q => (q:ℝ)/s.B ∈
    Icc (lowerFlux (parameter s) n w) (upperFlux (parameter s) n w)

variable {s : Source}

theorem tested (hs : checked s) (hw : w ∈ Ioo (0:ℚ) 1) {t : Test}
    (he : test s w n t) : means s w n (s.B * value (parameter s) w) t := by
  have ha := parameter_mem hs
  have hp := score_pair ha hw n
  have hm := certified (cast_unit ha) n (cast_unit hw)
  have hb := (calibration hs).2.2.1
  cases t with
  | unchecked => trivial
  | compatible q =>
    rw [test,decide_eq_true_eq] at he
    have hz := included hb (passes ha hw he.1 he.2)
    exact le_antisymm hz.2 hz.1
  | excluded q =>
    rw [test,decide_eq_true_eq,lower_lt_iff hp.1,upper_lt_iff hp.2,Rat.cast_div] at he
    change (s.B:ℝ)*value (parameter s) w ≠ (q:ℝ)
    rw [mul_comm]
    rcases he with h|h
    · exact ((div_lt_iff₀ hb).mp (h.trans_le hm.1)).ne'
    exact ((lt_div_iff₀ hb).mp (hm.2.trans_lt h)).ne
  | undetermined q =>
    rw [test,decide_eq_true_eq,upper_iff hp.1,lower_iff hp.2,Rat.cast_div] at he
    exact he

theorem exact_two {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) :
    value (2/3) w = ratio (2/3) w := by
  have hd := certified (show (2:ℝ)/3 ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num) 0 hw
  have hr : rate (2/3) 0 = 2/3 := by norm_num [rate]
  rw [lowerFlux,upperFlux,hr,min_self,max_self] at hd
  have hz : 0 < 1-2/3*w := by linarith [hw.2]
  rw [le_antisymm hd.2 hd.1,estimate,series,coeff,ratio]
  have hz' : 0 < 3-2*w := by linarith
  field_simp
  ring

end Kasumi.Impact.CubicFlux.Certificate
#print axioms Kasumi.Impact.CubicFlux.Certificate.tested
#print axioms Kasumi.Impact.CubicFlux.Certificate.exact_two
