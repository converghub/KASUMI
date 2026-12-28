import ContinuumSelect

/-! A weighted coefficient estimate extends through zero slip. It suffices
for a comparison of solutions without a prescribed lower bound. -/
noncomputable section
namespace Kasumi.ContinuumSelect
open SlipClock Set

def scale (ε : ℝ) := (6 + 6*ε^2) / ε

theorem radicand_difference (ε x y w v : ℝ)
    (hy : |y| ≤ 1) (hw : |w| ≤ 1) (hv : |v| ≤ 1) :
    |(|w * (x-w)| + ε^2*w^2) - (|v * (y-v)| + ε^2*v^2)| ≤
      |x-y| + (3 + 2*ε^2)*|w-v| := by
  have ha : |w+v| ≤ 2 := (abs_add_le w v).trans (by linarith only [hw, hv])
  have hb : |y-(w+v)| ≤ 3 := (abs_sub _ _).trans (by linarith only [hy, ha])
  have hc : |w*(x-w) - v*(y-v)| ≤ |x-y| + 3*|w-v| := by
    rw [show w*(x-w) - v*(y-v) = w*(x-y) + (y-(w+v))*(w-v) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hw)
      (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  have hs : |ε^2*w^2 - ε^2*v^2| ≤ ε^2*(2*|w-v|) := by
    rw [← mul_sub, sq_sub_sq, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) (sq_nonneg _)
  rw [add_sub_add_comm, show |x-y| + (3 + 2*ε^2)*|w-v| =
    |x-y| + 3*|w-v| + ε^2*(2*|w-v|) by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_abs_sub_abs_le_abs_sub _ _).trans hc) hs)

theorem root_difference (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ Real.sqrt a) :
    c * |Real.sqrt a - Real.sqrt b| ≤ |a-b| := by
  calc
    _ ≤ (Real.sqrt a + Real.sqrt b) * |Real.sqrt a - Real.sqrt b| :=
      mul_le_mul_of_nonneg_right (hc.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
        (abs_nonneg _)
    _ = |a-b| := by
      rw [← abs_of_nonneg (show 0 ≤ Real.sqrt a + Real.sqrt b by positivity),
        ← abs_mul, ← sq_sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]

theorem fast_weighted (ε x y w v : ℝ)
    (hy : |y| ≤ 1) (hw : |w| ≤ 1) (hv : |v| ≤ 1) :
    ε * |w| * |fast ε x w - fast ε y v| ≤ 2*(|x-y| + (3 + 2*ε^2)*|w-v|) := by
  have h := (root_difference _ _ _ (by positivity) (by positivity) (root_floor ε x w)).trans
    (radicand_difference ε x y w v hy hw hv)
  rw [fast, fast, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [h]

theorem weighted (ε x y w v : ℝ) (he : 0 < ε)
    (hy : |y| ≤ 1) (hw : |w| ≤ 1) (hv : |v| ≤ 1) :
    |w| * |slow ε x w - slow ε y v| ≤ scale ε * (|x-y| + |w-v|) ∧
    |w| * |fast ε x w - fast ε y v| ≤ scale ε * (|x-y| + |w-v|) := by
  have hf := fast_weighted ε x y w v hy hw hv
  have hs : |slow ε x w - slow ε y v| ≤ |fast ε x w - fast ε y v| + 2*ε*|w-v| := by
    rw [show slow ε x w - slow ε y v = fast ε x w - fast ε y v - 2*ε*(|w|-|v|) by
      unfold slow fast; ring]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_pos (show 0 < 2*ε by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (by positivity)
  have hb : ε * |w| * (2*ε*|w-v|) ≤ ε*1*(2*ε*|w-v|) := by gcongr
  have hd : 0 ≤ ε^2*|x-y| := by positivity
  have hd' : 0 ≤ ε^2*|w-v| := by positivity
  rw [scale, div_mul_eq_mul_div]
  constructor <;> apply (le_div_iff₀ he).mpr
  · have hl := mul_le_mul_of_nonneg_left hs (show 0 ≤ ε * |w| by positivity)
    linarith only [hl, hf, hb, hd, abs_nonneg (x-y)]
  linarith only [hf, hd, hd', abs_nonneg (x-y)]

theorem gain_lipschitz (ε δ x y w v : ℝ) (he : 0 < ε) (hδ : 0 < δ)
    (hy : |y| ≤ 1) (hw : |w| ≤ 1) (hv : |v| ≤ 1) (hl : δ ≤ |w|) :
    |slow ε x w - slow ε y v| ≤ scale ε / δ * (|x-y| + |w-v|) ∧
    |fast ε x w - fast ε y v| ≤ scale ε / δ * (|x-y| + |w-v|) := by
  obtain ⟨hs, hf⟩ := weighted ε x y w v he hy hw hv
  rw [div_mul_eq_mul_div]
  constructor <;> apply (le_div_iff₀ hδ).mpr <;> rw [mul_comm]
  · exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans hs
  exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans hf

theorem one_sided (L a b w v : ℝ) (hb : 1 ≤ b)
    (h : |w| * |a-b| ≤ L * |w-v|) :
    (w-v) * (-a*w - -b*v) ≤ L * (w-v)^2 := by
  have hd : (w-v) * (-(w*(a-b))) ≤ L * (w-v)^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_neg, abs_mul]
    calc
      _ ≤ |w-v| * (L * |w-v|) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = L * (w-v)^2 := by rw [mul_left_comm, ← sq, sq_abs]
  linarith only [hd, mul_nonneg (zero_le_one.trans hb) (sq_nonneg (w-v))]

theorem solution_bound {κ : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {T : ℝ}
    (hg : ∀ x v, 1 ≤ κ x v) (h₀ : w 0 = 1)
    (hw : ∀ s ∈ Icc 0 T, HasDerivAt w (-(κ (d s) (w s)) * w s) s)
    (t : ℝ) (ht : t ∈ Icc 0 T) : |w t| ≤ 1 := by
  have h (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun u => -(w u)^2) (2 * κ (d s) (w s) * (w s)^2) s := by
    convert ((hw s ⟨hs.1, hs.2.trans ht.2⟩).pow 2).neg using 1
    norm_num
    ring
  have hle := PhaseODE.ordered ht.1 h (fun s _ => by
    have := zero_le_one.trans (hg (d s) (w s))
    positivity)
  rw [h₀, neg_le_neg_iff] at hle
  exact abs_le_of_sq_le_sq hle zero_le_one

theorem unique {κ : ℝ → ℝ → ℝ} {w v : ℝ → ℝ} {T L : ℝ}
    (hg : ∀ x u, 1 ≤ κ x u)
    (hl : ∀ x u z, |x| ≤ 1 → |u| ≤ 1 → |z| ≤ 1 →
      |u| * |κ x u - κ x z| ≤ L * |u-z|)
    (hw₀ : w 0 = 1) (hv₀ : v 0 = 1)
    (hw : ∀ s ∈ Icc 0 T, HasDerivAt w (-(κ (d s) (w s)) * w s) s)
    (hv : ∀ s ∈ Icc 0 T, HasDerivAt v (-(κ (d s) (v s)) * v s) s) :
    EqOn w v (Icc 0 T) := by
  intro t ht
  let diff := fun u => w u - v u
  let vel := fun s => -(κ (d s) (w s)) * w s - -(κ (d s) (v s)) * v s
  have h (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt
      (fun u => -((diff u)^2 * Real.exp (-2*L*u)))
      (2 * (L * (diff s)^2 - diff s * vel s) * Real.exp (-2*L*s)) s := by
    have hs' := Icc_subset_Icc_right ht.2 hs
    convert ((((hw s hs').sub (hv s hs')).pow 2).mul
      ((hasDerivAt_id' s).const_mul (-2*L)).exp).neg using 1
    norm_num [diff, vel]
    ring
  have hle := PhaseODE.ordered ht.1 h (fun s hs => by
    have hs' := Icc_subset_Icc_right ht.2 hs
    have hd : |d s| ≤ 1 := by rw [abs_of_pos (d_pos s)]; exact d_le s hs.1
    have hb : 0 ≤ L * (diff s)^2 - diff s * vel s := sub_nonneg.mpr
      (one_sided L _ _ _ _ (hg _ _) (hl (d s) (w s) (v s) hd
        (solution_bound hg hw₀ hw s hs') (solution_bound hg hv₀ hv s hs')))
    positivity)
  simp only [diff, hw₀, hv₀, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul,
    neg_zero, neg_nonneg] at hle
  by_contra hn
  exact (not_lt.mpr hle) (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) (Real.exp_pos _))

theorem slow_unique (ε T : ℝ) (he : 0 < ε) (w : ℝ → ℝ) (h₀ : w 0 = 1)
    (hw : ∀ s ∈ Icc 0 T, HasDerivAt w (-(slow ε (d s) (w s)) * w s) s) :
    EqOn w d (Icc 0 T) := by
  refine unique (L := scale ε) (slow_ge ε) ?_ h₀ d_zero hw (fun s _ => slow_rate ε s he)
  intro x u z hx hu hz
  simpa using (weighted ε x x u z he hx hu hz).1

theorem fast_unique (ε T : ℝ) (he : 0 < ε) (w : ℝ → ℝ) (h₀ : w 0 = 1)
    (hw : ∀ s ∈ Icc 0 T, HasDerivAt w (-(fast ε (d s) (w s)) * w s) s) :
    EqOn w (branch ε) (Icc 0 T) := by
  refine unique (L := scale ε) (fast_ge ε) ?_ h₀ (branch_zero ε) hw
    (fun s hs => branch_rate ε s he hs.1)
  intro x u z hx hu hz
  simpa using (weighted ε x x u z he hx hu hz).2

theorem heat_integral (κ : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hc : Continuous (fun p : ℝ × ℝ => κ p.1 p.2)) (h₀ : w 0 = 1)
    (hw : ∀ s ∈ Icc 0 T, HasDerivAt w (-(κ (d s) (w s)) * w s) s) :
    (∫ s in (0:ℝ)..T, 4 * κ (d s) (w s) * w s ^ 2) = accumulated (w T) := by
  have h (s : ℝ) (hs : s ∈ uIcc 0 T) : HasDerivAt (fun t => accumulated (w t))
      (4 * κ (d s) (w s) * w s ^ 2) s := by
    rw [uIcc_of_le hT] at hs
    convert (((hw s hs).pow 2).const_sub 1).const_mul 2 using 1
    norm_num
    ring
  have hi : ContinuousOn (fun s => 4 * κ (d s) (w s) * w s ^ 2) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    have hd : ContinuousOn d (Icc 0 T) := fun t _ => (d_rate t).continuousAt.continuousWithinAt
    have hv : ContinuousOn w (Icc 0 T) := fun t ht => (hw t ht).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul (hc.comp_continuousOn (hd.prodMk hv))).mul (hv.pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hi.intervalIntegrable, h₀]
  simp [accumulated]

theorem slow_integral (ε T : ℝ) (he : 0 < ε) (hT : 0 ≤ T) :
    (∫ s in (0:ℝ)..T, 4 * slow ε (d s) (d s) * d s ^ 2) = accumulated (d T) := by
  exact heat_integral (slow ε) d T hT (by unfold slow; fun_prop) d_zero
    (fun s _ => slow_rate ε s he)

theorem fast_integral (ε T : ℝ) (he : 0 < ε) (hT : 0 ≤ T) :
    (∫ s in (0:ℝ)..T, 4 * fast ε (d s) (branch ε s) * branch ε s ^ 2) =
    accumulated (branch ε T) := by
  exact heat_integral (fast ε) (branch ε) T hT (by unfold fast; fun_prop) (branch_zero ε)
    (fun s hs => branch_rate ε s he hs.1)

theorem integral_separation (ε : ℝ) (he : 0 < ε) :
    9/50 ≤ (∫ s in (0:ℝ)..Real.log 2, 4 * fast ε (d s) (branch ε s) * branch ε s ^ 2) -
      (∫ s in (0:ℝ)..Real.log 2, 4 * slow ε (d s) (d s) * d s ^ 2) := by
  have ht : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [fast_integral ε _ he ht, slow_integral ε _ he ht]
  exact heat_separation ε he

end Kasumi.ContinuumSelect
#print axioms Kasumi.ContinuumSelect.radicand_difference
#print axioms Kasumi.ContinuumSelect.root_difference
#print axioms Kasumi.ContinuumSelect.fast_weighted
#print axioms Kasumi.ContinuumSelect.weighted
#print axioms Kasumi.ContinuumSelect.gain_lipschitz
#print axioms Kasumi.ContinuumSelect.one_sided
#print axioms Kasumi.ContinuumSelect.solution_bound
#print axioms Kasumi.ContinuumSelect.unique
#print axioms Kasumi.ContinuumSelect.slow_unique
#print axioms Kasumi.ContinuumSelect.fast_unique
#print axioms Kasumi.ContinuumSelect.heat_integral
#print axioms Kasumi.ContinuumSelect.slow_integral
#print axioms Kasumi.ContinuumSelect.fast_integral
#print axioms Kasumi.ContinuumSelect.integral_separation
