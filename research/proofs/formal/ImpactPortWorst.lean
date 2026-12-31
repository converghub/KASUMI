import ImpactPortLinear

/-! Best uniform noise multiplier for the three outputs in the certified residual regime. Worst case at h = n = j = 1, in the spatial coordinate. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

theorem costs (hh : 0 < h) (hn : 0 < n) (hj : 0 < j) :
    let u := rho h n j
    let t := eta h n j
    cost (rows h n j 0) 1 = 3+2*u ∧
    cost (rows h n j 1) 1 = 2+|t-u|+|2-(t-u)| ∧
    cost (rows h n j 2) 1 = 2*(t-1) := by
  have hp := rho_positive hh hn hj
  have hq := eta_strict hh hn hj
  have hneg : -1-rho h n j < 0 := by linarith only [hp]
  simp [rows,cost,Fin.sum_univ_three,abs_of_pos hp,abs_of_neg hneg,abs_of_pos
    (sub_pos.mpr hq),abs_of_neg (sub_neg.mpr hq)]
  constructor
  · ring
  constructor <;> ring

theorem estimate (hh : 0 < h) (hn : 0 < n) (hj : 0 < j) (hc : eps h j ≤ 1/2)
    (i : Fin 3) : cost (rows h n j i) 1 ≤ worst := by
  obtain ⟨hp,hq⟩ := eta_bounds hh hn hj hc
  have ha := rho_positive hh hn hj
  have hb := worst_spatial hh hn hj
  obtain ⟨hx,hy,hz⟩ := costs hh hn hj
  fin_cases i
  · change cost (rows h n j 0) 1 ≤ worst
    rw [hx,worst]
    linarith only [hb]
  · change cost (rows h n j 1) 1 ≤ worst
    rw [hy,abs_of_pos (show 0 < 2-(eta h n j-rho h n j) by linarith)]
    rcases le_total (rho h n j) (eta h n j) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [worst_large]
    rw [abs_of_nonpos (sub_nonpos.mpr h),worst]
    linarith only [hb,hp]
  change cost (rows h n j 2) 1 ≤ worst
  rw [hz]
  linarith only [hq,worst_large]

theorem noise (hh : 0 < h) (hn : 0 < n) (hj : 0 < j) (hc : eps h j ≤ 1/2)
    {x y : Triple} {ε : ℝ} (he : ∀ k, |x k-y k| ≤ ε) (i : Fin 3) :
    |infer h n j x i-infer h n j y i| ≤ worst*ε := by
  have hp := (abs_nonneg _).trans (he 0)
  refine (radius hh hn hj (d:=fun _ => ε) he i).trans ?_
  refine le_trans (b:=cost (rows h n j i) 1*ε) ?_
    (mul_le_mul_of_nonneg_right (estimate hh hn hj hc i) hp)
  simp only [cost,Pi.one_apply,mul_one,Finset.sum_mul]
  exact le_rfl

theorem optimum :
    IsLeast {K : ℝ | ∀ h : ℝ, 0 < h → ∀ n j : ℕ, 0 < n → 0 < j → eps h j ≤ 1/2 →
      ∀ x y : Triple, (∀ k, |x k-y k| ≤ 1) →
        ∀ i, |infer h n j x i-infer h n j y i| ≤ K} worst := by
  refine ⟨fun _ hh _ _ hn hj hc _ _ he i => by simpa using noise hh hn hj hc he i,?_⟩
  intro K hK
  obtain ⟨y,hy,he⟩ := witness (d:=1) zero_le_one (rows 1 1 1 0)
  have e := hK 1 one_pos 1 1 Nat.one_pos Nat.one_pos (by norm_num [eps,Relax.fraction]) y 0
    (fun i => by simpa using (hy i).le) 0
  rw [by_rows one_pos Nat.one_pos Nat.one_pos,by_rows one_pos Nat.one_pos Nat.one_pos,
    he,(costs one_pos Nat.one_pos Nat.one_pos).1,peak_exact,show value (rows 1 1 1 0) 0 = 0
      by simp [value],sub_zero] at e
  exact (le_abs_self _).trans e

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.costs
#print axioms Kasumi.Impact.Port.estimate
#print axioms Kasumi.Impact.Port.noise
#print axioms Kasumi.Impact.Port.optimum
