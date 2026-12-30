import ImpactPortRatio

/-! At fixed step size the unit drag gain is strictly increasing both in the number of nontrivial solves and in the number of sweeps. An initially negative gain eventually turns positive. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

open Filter
open scoped Topology

def cross (x y : ℝ) (n : ℕ) :=
  y^n*(1-y)*(1-x^n) - x^n*(1-x)*(1-y^n)

theorem cross_succ (x y : ℝ) (n : ℕ) :
    cross x y (n+1) = y*cross x y n + (y-x)*x^n*(1-x)*(1-y^(n+1)) := by
  rw [cross,cross,pow_succ,pow_succ]
  ring

theorem cross_pos (hx : 0 < x) (hxy : x < y) (hy : y < 1) (n : ℕ) :
    0 < cross x y (n+1) := by
  induction n with
  | zero =>
    simp only [cross_succ x y 0,show cross x y 0 = 0 by simp [cross],mul_zero,zero_add,pow_zero,
      mul_one,pow_one]
    exact mul_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr (hxy.trans hy))) (sub_pos.mpr hy)
  | succ n ih =>
    have h := hx.trans hxy
    rw [cross_succ]
    exact add_pos (mul_pos h ih) (mul_pos (mul_pos (mul_pos (sub_pos.mpr hxy)
      (pow_pos hx _)) (sub_pos.mpr (hxy.trans hy)))
      (sub_pos.mpr (pow_lt_one₀ h.le hy (by omega))))

theorem ratio_mono (hx : 0 < x) (hxy : x < y) (hy : y < 1) (hn : 0 < n) :
    ratio x y n < ratio x y (n+1) := by
  have q (i : ℕ) (hi : 0 < i) := sub_pos.mpr (pow_lt_one₀ hx.le (hxy.trans hy) hi.ne')
  rw [ratio,ratio,div_lt_div_iff₀ (q n hn) (q _ (Nat.succ_pos n)),pow_succ,pow_succ]
  have hp : 0 < cross x y n := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact cross_pos hx hxy hy l
  unfold cross at hp
  linarith only [hp]

theorem net_mono (hh : 0 < h) (hj : 0 < j) (hn : 0 < n) (hnm : n < m) :
    net h n j < net h m j := by
  induction m, hnm using Nat.le_induction with
  | base =>
    rw [net_eq,net_eq]
    exact sub_lt_sub_right (ratio_mono (pressure hh).1 (momentum_order hh j)
      (retained_lag hh hj) hn) _
  | succ m h' ih =>
    refine ih.trans ?_
    rw [net_eq,net_eq]
    exact sub_lt_sub_right (ratio_mono (pressure hh).1 (momentum_order hh j)
      (retained_lag hh hj) (by omega)) _

theorem net_limit (hh : 0 < h) (hj : 0 < j) :
    Tendsto (fun n => net h n j) atTop (𝓝 (1-cut h)) := by
  obtain ⟨ha,hb⟩ := pressure hh
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one ha.le hb
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one
    (ha.trans (momentum_order hh j)).le (retained_lag hh hj)
  simp only [net_eq,ratio]
  simpa only [sub_zero,div_one] using
    (((hq.const_sub 1).div (hp.const_sub 1) (by norm_num)).sub_const (cut h))

theorem eventually_positive (hh : 0 < h) (hj : 0 < j) :
    ∀ᶠ n in atTop, 0 < net h n j :=
  (net_limit hh hj).eventually (lt_mem_nhds (sub_pos.mpr (cut_interval hh).2))

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.cross_succ
#print axioms Kasumi.Impact.Port.cross_pos
#print axioms Kasumi.Impact.Port.ratio_mono
#print axioms Kasumi.Impact.Port.net_mono
#print axioms Kasumi.Impact.Port.net_limit
#print axioms Kasumi.Impact.Port.eventually_positive
