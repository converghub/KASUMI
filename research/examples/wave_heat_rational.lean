import wave_heat

/-! WP53. Rational gains from a laboratory support box.

An exponential majorant, explicit volume bounds and a signal residual
give rational error bars for changes of the eight exact observables.
The trial integrals themselves remain mathematical integrals. -/
noncomputable section
namespace Kasumi.Drive.Heating
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

section

variable {R A B D T u : ℝ} {W : Set X} {φ : Scalar}

theorem coordinate_bound (h : W ⊆ closedBall (0 : X) R) (p : X) (hp : p ∈ W) (i : Slot) :
    |p i| ≤ R := by
  have hv := mem_closedBall.mp (h hp)
  rw [dist_zero_right] at hv
  exact (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm p i).trans hv)

theorem support_box (Y Z : ℝ) (hR : 0 ≤ R) (h : W ⊆ closedBall (0 : X) R)
    (ha : (|Z|+|Y|)*R ≤ A) : Support Y Z W A R := by
  refine ⟨le_trans (by positivity) ha,hR,?_,fun p hp => coordinate_bound h p hp 0⟩
  intro p hp
  refine (abs_add_le _ _).trans (le_trans ?_ ha)
  rw [abs_mul,abs_neg,abs_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (coordinate_bound h p hp 2) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (coordinate_bound h p hp 3) (abs_nonneg _))

theorem footprint_box (hR : 0 ≤ R) (h : W ⊆ closedBall (0 : X) R) :
    footprint W ⊆ closedBall (0 : Vec) R := by
  rintro _ ⟨p,hp,rfl⟩
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hR]
  intro j
  rw [Real.norm_eq_abs]
  fin_cases j
  · exact coordinate_bound h p hp 0
  · exact coordinate_bound h p hp 2
  · exact coordinate_bound h p hp 3

theorem cube_volume {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)} (hR : 0 ≤ R)
    (h : S ⊆ closedBall 0 R) : volume.real S ≤ (2*R)^Fintype.card ι := by
  refine (measureReal_mono h ?_).trans_eq ?_
  · rw [Real.volume_pi_closedBall _ hR]
    exact ENNReal.ofReal_ne_top
  rw [Measure.real,Real.volume_pi_closedBall _ hR,ENNReal.toReal_ofReal (by positivity)]

theorem area_box (hw : IsCompact W) (hR : 0 ≤ R) (h : W ⊆ closedBall (0 : X) R) :
    area W ≤ R*(2*R)^3 := by
  have g := footprint_box hR h
  have hg : volume.real (footprint W) ≤ (2*R)^3 := by
    simpa only [Axis,Fintype.card_fin] using cube_volume hR g
  refine (le_abs_self _).trans ?_
  rw [area,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const
    (compact_footprint hw).measure_lt_top ?_).trans (mul_le_mul_of_nonneg_left hg hR)
  intro p hp
  have hi := mem_closedBall.mp (g hp)
  rw [dist_zero_right] at hi
  rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
  exact (norm_le_pi_norm p 0).trans hi

/-- A rational exponential majorant is available whenever the degree
exceeds the phase cap. -/
theorem exp_majorant {n : ℕ} (hn : 0 < n) (ha : A < n) :
    Real.exp A ≤ ((1-A/(n:ℝ))⁻¹)^n := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < 1-A/(n:ℝ) := sub_pos.mpr ((div_lt_one h).mpr ha)
  have e : 1-A/(n:ℝ) ≤ Real.exp (-(A/(n:ℝ))) := by
    simpa only [neg_add_eq_sub] using Real.add_one_le_exp (-(A/(n:ℝ)))
  rw [Real.exp_neg] at e
  have t : Real.exp (A/(n:ℝ)) ≤ (1-A/(n:ℝ))⁻¹ :=
    (le_inv_comm₀ (Real.exp_pos _) hp).mpr e
  have h₀ := pow_le_pow_left₀ (Real.exp_pos _).le t n
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ h.ne'] at h₀
  exact h₀

end

section

/-- An algebraic version usable over both the rationals and the reals.
E bounds exp A, H is heat u, and P is pressure u. -/
def estimate {𝕜 : Type*} [Field 𝕜] (B D R A u E H P : 𝕜) : Fin 8 → 𝕜 :=
  ![(2*u^2/3*E + H*(E*A))*B*(2*R)^3 + (H*E)*D*(R*(2*R)^3),
    (20*(u*E)*(E+u*(E*A)) + 48*(u*E))*B*(2*R)^4 +
      (20*(u*E)*(4/3*(u-1)*E))*B*(R*(2*R)^3),
    0,0,2*D*(R*(2*R)^3),
    (4*u/3+R)*D*(2*R)^4 + (P-1/2)*D*(R*(2*R)^3),0,0]

variable {R A B D u E : ℝ} {W : Set X}

theorem gains_majorized (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hu : 1 ≤ u) (hE : Real.exp A ≤ E) (hw : IsCompact W)
    (h : W ⊆ closedBall (0 : X) R) (i : Fin 8) :
    gain W B D u A R i ≤ estimate B D R A u E (heat u) (pressure u) i := by
  have he := (Real.exp_pos _).le.trans hE
  have hg := heat_nonneg hu
  have hp : 0 ≤ pressure u - 1/2 := by unfold pressure; nlinarith
  have hu' := zero_le_one.trans hu
  have hd := sub_nonneg.mpr hu
  have hv : volume.real W ≤ (2*R)^4 := by
    simpa only [Slot,Fintype.card_fin] using cube_volume hR h
  have hf : volume.real (footprint W) ≤ (2*R)^3 := by
    simpa only [Axis,Fintype.card_fin] using cube_volume hR (footprint_box hR h)
  have hs := area_box hw hR h
  have hs' := area_nonneg W
  have hv' := measureReal_nonneg (μ := volume) (s := W)
  have hf' := measureReal_nonneg (μ := volume) (s := footprint W)
  fin_cases i <;>
    simp only [gain,estimate,shockRate,shockSlope,dragRate,dragSlope,dragJump,growthRate,
      sheetRate,bulkRate,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
    <;> norm_num <;> gcongr

theorem estimate_cast (B D R A u E H P : ℚ) (i : Fin 8) :
    ((estimate B D R A u E H P i : ℚ) : ℝ) =
      estimate (B:ℝ) D R A u E H P i := by
  fin_cases i <;> simp [estimate]

end

section

/-- The degree always exceeds the prescribed phase cap. -/
def degree (A : ℚ) (n : ℕ) := (⌊A⌋₊+1)*(n+1)

def expCap (A : ℚ) (n : ℕ) :=
  ((1-A/(degree A n : ℚ))⁻¹)^degree A n

def rationalGain (B D R A u : ℚ) (n : ℕ) (i : Fin 8) :=
  estimate B D R A u (expCap A n) (trialHeat u) ((4*u^2-1)/6) i

def residualRadius (k d ε y : ℚ) := 3/4 * (ε + |d-trial k y|)

def errorBar (B D R A k d ε y : ℚ) (n : ℕ) (i : Fin 8) :=
  let r := residualRadius k d ε y
  rationalGain B D R A (y+r) n i * r

theorem exp_cap (A : ℚ) (n : ℕ) : Real.exp A ≤ (expCap A n : ℝ) := by
  have h : ⌊A⌋₊+1 ≤ degree A n := Nat.le_mul_of_pos_right _ (by omega)
  have h₁ : 0 < degree A n := lt_of_lt_of_le (Nat.succ_pos _) h
  have h₂ : A < (degree A n : ℚ) :=
    (Nat.lt_floor_add_one A).trans_le (by exact_mod_cast h)
  have h₃ : (A:ℝ) < degree A n := by exact_mod_cast h₂
  simpa only [expCap,Rat.cast_pow,Rat.cast_inv,Rat.cast_sub,Rat.cast_one,Rat.cast_div,
    Rat.cast_natCast] using exp_majorant h₁ h₃

variable {B D R A u k d ε y : ℚ} {Y Z : ℝ} {φ : Scalar}

theorem rational_bound (hR : 0 ≤ R) (hu : 1 ≤ u) (t : Envelope φ B D)
    (h : tsupport φ ⊆ closedBall (0 : X) R) (ha : (|Z|+|Y|)*R ≤ A) (n : ℕ) (i : Fin 8) :
    gain (tsupport φ) B D u A R i ≤ (rationalGain B D R A u n i : ℝ) := by
  have hv : (0:ℝ) ≤ R := by exact_mod_cast hR
  have hw : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hs := support_box Y Z hv h ha
  have e : (((4*u^2-1)/6:ℚ):ℝ) = pressure u := by simp [pressure]
  rw [rationalGain,estimate_cast,heat_cast,e]
  exact gains_majorized hv hs.phase_nonneg (value_nonneg t) (derivative_nonneg t) hw
    (exp_cap _ _) t.test.compact h i

theorem residual_cast (k d ε y : ℚ) :
    (residualRadius k d ε y : ℝ) = 3/4 * ((ε:ℝ) + |(d:ℝ)-response k y|) := by
  simp [residualRadius,trial_cast]

theorem rational_error {M b a x δ : ℝ} {p : Active.Mixed}
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M) (t : Envelope φ B D)
    (hR : 0 ≤ R) (hw : tsupport φ ⊆ closedBall (0 : X) R) (hA : (|Z|+|Y|)*R ≤ A)
    (hk : 0 ≤ k) (hx : 1 < x) (hy : 1 < y)
    (hp : Onset.Closed (wave x) M Y Z b a δ p) (hz : |signal k p-d| ≤ ε)
    (n : ℕ) (e f : Readouts) (i : Fin 8) :
    |p.eight φ e i - (field M Y Z b a y).eight φ f i| ≤
      (errorBar B D R A k d ε y n i : ℝ) + |reading e i - reading f i| := by
  have hv : (0:ℝ) ≤ R := by exact_mod_cast hR
  have hk' : (0:ℝ) ≤ k := by exact_mod_cast hk
  have hy' : (1:ℝ) < y := by exact_mod_cast hy
  obtain ⟨he,r⟩ := residual_report M Y Z hb ha hM t (support_box Y Z hv hw hA) hk' hx hy' hp hz
  rw [← residual_cast] at he r
  have h₀ := (abs_nonneg _).trans he
  have h₁ : (0:ℚ) ≤ residualRadius k d ε y := by exact_mod_cast h₀
  have h₂ := rational_bound hR (hy.le.trans (le_add_of_nonneg_right h₁)) t hw hA n i
  rw [Rat.cast_add] at h₂
  rw [errorBar,Rat.cast_mul]
  exact (r.all_terms e f i).trans (add_le_add (mul_le_mul_of_nonneg_right h₂ h₀) le_rfl)

end

section

/-- Allocate one error budget to the relative Mach parameter and the
sum of the absolute changes of all eight tested channels. -/
def amplification (B D R A d : ℚ) (n : ℕ) :=
  1 + ∑ i, |rationalGain B D R A (1+d) n i|

def tolerance (B D R A d τ : ℚ) (n : ℕ) := τ / amplification B D R A d n

def solve (B D R A k d τ : ℚ) (n : ℕ) :=
  runCenter k d (tolerance B D R A d τ n)

variable {B D R A k d τ : ℚ} {M Y Z b a x δ : ℝ} {p : Active.Mixed} {φ : Scalar}

theorem amplification_pos (B D R A d : ℚ) (n : ℕ) :
    0 < amplification B D R A d n :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem tolerance_pos (B D R A d : ℚ) (n : ℕ) (hτ : 0 < τ) :
    0 < tolerance B D R A d τ n := div_pos hτ (amplification_pos _ _ _ _ _ _)

theorem solve_inside (B D R A : ℚ) (n : ℕ) (hk : 0 ≤ k) (hd : 1/2 < d) (hτ : 0 < τ) :
    (solve B D R A k d τ n : ℝ) ∈ Ioc 1 (1+(d:ℝ)) := by
  have he := tolerance_pos B D R A d n hτ
  have w := run_spec hk hd he
  exact ⟨w.openEnd.trans_le (sub_le_self _ w.radius),(center_inside hk hd _).2⟩

theorem solve_distance (B D R A : ℚ) (n : ℕ) (hk : 0 ≤ k) (hd : 1/2 < d) (hτ : 0 < τ) :
    |recover k d - (solve B D R A k d τ n : ℝ)| < tolerance B D R A d τ n := by
  have he := tolerance_pos B D R A d n hτ
  have hg : (0:ℝ) ≤ k := by exact_mod_cast hk
  have hd' : (0:ℝ) ≤ d := by exact_mod_cast (by linarith : (0:ℚ) ≤ d)
  have h₁ : 1 ≤ upper k (1+(d:ℝ)) := (show 1 ≤ lower 1 by norm_num [lower]).trans
    (slope_order hg (le_add_of_nonneg_right hd'))
  have h₂ := (le_mul_of_one_le_left (abs_nonneg _) h₁).trans_lt (run_error hk hd he)
  exact h₂.trans_le (Rat.cast_le.mpr (run_radius hk hd he).2.1)

theorem solve_sum (hb : 0 ≤ b) (ha : 0 ≤ a)
    (t : Envelope φ B D) (hR : 0 ≤ R) (hw : tsupport φ ⊆ closedBall (0 : X) R)
    (hA : (|Z|+|Y|)*R ≤ A) (hk : 0 ≤ k) (hd : 1/2 < d) (hτ : 0 < τ)
    (hp : Onset.Closed (wave (recover k d)) M Y Z b a δ p)
    (n : ℕ) (e : Readouts) :
    let y : ℝ := solve B D R A k d τ n
    let q := field M Y Z b a y
    |recover k d - y| + ∑ i, |p.eight φ e i - q.eight φ e i| < τ := by
  intro y q
  have hk' : (0:ℝ) ≤ k := by exact_mod_cast hk
  have hd' : (1:ℝ)/2 < d := by simpa using (Rat.cast_lt (K := ℝ)).mpr hd
  have hd₀ : (1:ℚ) ≤ 1+d := by linarith
  have hx := (recover_spec hk' hd').1
  have hy := solve_inside B D R A n hk hd hτ
  have hl := lt_min hx hy.1
  have hc := (canonical M Y Z hb ha hy.1).2
  have hg := support_box Y Z (Rat.cast_nonneg.mpr hR) hw hA
  let Δ := |recover k d - y|
  have hΔ : 0 ≤ Δ := abs_nonneg _
  have hstep (i : Fin 8) : |p.eight φ e i - q.eight φ e i| ≤
      (|rationalGain B D R A (1+d) n i|:ℚ) * Δ := by
    have hr := ledger_change M Y Z hb ha hl t hg
      ⟨min_le_left _ _,recover_upper hk hd⟩ ⟨min_le_right _ _,hy.2⟩ hp hc e e i
    rw [sub_self,abs_zero,add_zero] at hr
    have he := rational_bound hR hd₀ t hw hA n i
    rw [Rat.cast_add,Rat.cast_one] at he
    exact hr.trans (mul_le_mul_of_nonneg_right
      (he.trans (Rat.cast_le.mpr (le_abs_self _))) hΔ)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hstep i)
  rw [← Finset.sum_mul,← Rat.cast_sum] at hsum
  have hfin := solve_distance B D R A n hk hd hτ
  have ham : (0:ℝ) < amplification B D R A d n := Rat.cast_pos.mpr (amplification_pos _ _ _ _ _ _)
  rw [tolerance,Rat.cast_div,lt_div_iff₀ ham] at hfin
  rw [amplification,Rat.cast_add,Rat.cast_one,mul_comm,add_mul,one_mul] at hfin
  exact lt_of_le_of_lt (add_le_add le_rfl hsum) hfin

/-- Finite rational bisection attains a prescribed error budget for every
closed state matching the exact scalar observation. The trial integral
is evaluated mathematically. Its numerical integration is separate. -/
theorem solve_spec (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (t : Envelope φ B D) (hR : 0 ≤ R) (hw : tsupport φ ⊆ closedBall (0 : X) R)
    (hA : (|Z|+|Y|)*R ≤ A) (hk : 0 ≤ k) (hd : 1/2 < d) (hτ : 0 < τ)
    (hx : 1 < x) (hp : Onset.Closed (wave x) M Y Z b a δ p)
    (hz : signal k p = d) (n : ℕ) (e : Readouts) :
    let y : ℝ := solve B D R A k d τ n
    let q := field M Y Z b a y
    1 < y ∧ WeakSystem q φ ∧
      (∑ i, q.eight φ e i) = e.stopped + q.outflow φ - q.reversible φ ∧
      |x-y| + ∑ i, |p.eight φ e i - q.eight φ e i| < τ := by
  intro y q
  have hy := (solve_inside B D R A n hk hd hτ).1
  have hc := (canonical M Y Z hb ha hy).2
  refine ⟨hy,(hc.tests φ t.test).2,balanced M Y Z hc t.test e,?_⟩
  have hk' : (0:ℝ) ≤ k := by exact_mod_cast hk
  have hd' : (1:ℝ)/2 < d := by simpa using (Rat.cast_lt (K := ℝ)).mpr hd
  obtain ⟨h₁,h₂⟩ := recover_spec hk' hd'
  rw [closed_signal M Y Z hb ha hM hx hp] at hz
  have he := (strict hk').injOn hx.le h₁.le (hz.trans h₂.symm)
  subst x
  exact solve_sum hb ha t hR hw hA hk hd hτ hp n e

end

section

variable {M Y Z b a : ℝ} {φ : Scalar} {k d τ : ℚ}

theorem rational_inputs (Y Z : ℝ) (t : Test univ φ) :
    ∃ B D R A : ℚ, Envelope φ B D ∧ 0 ≤ R ∧
      tsupport φ ⊆ closedBall (0 : X) R ∧ (|Z|+|Y|)*R ≤ A := by
  obtain ⟨U,V,h⟩ := envelope t
  obtain ⟨r,h₀⟩ := (show IsCompact (tsupport φ) from t.compact).isBounded.subset_closedBall 0
  obtain ⟨B,hB⟩ := exists_nat_gt U
  obtain ⟨D,hD⟩ := exists_nat_gt V
  obtain ⟨R,hR⟩ := exists_nat_gt r
  obtain ⟨A,hA⟩ := exists_nat_gt ((|Z|+|Y|)*(R:ℝ))
  refine ⟨B,D,R,A,⟨t,?_,?_⟩,by positivity,?_,?_⟩
  · intro p
    rw [Rat.cast_natCast]
    exact (h.values p).trans hB.le
  · intro p
    rw [Rat.cast_natCast]
    exact (h.gradient p).trans hD.le
  · rw [Rat.cast_natCast]
    exact h₀.trans (closedBall_subset_closedBall hR.le)
  simpa only [Rat.cast_natCast] using hA.le

/-- A nonempty exact observation class and a uniform thermal approximation
for every member, with the same center across all readouts. -/
theorem finite (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M) (Y Z : ℝ)
    (t : Test univ φ) (hk : 0 ≤ k) (hd : 1/2 < d) (hτ : 0 < τ) :
    (∃ x p, Observed M Y Z b a k d x p) ∧
    ∃ B D R A : ℚ, Envelope φ B D ∧ 0 ≤ R ∧ tsupport φ ⊆ closedBall (0 : X) R ∧
      (|Z|+|Y|)*R ≤ A ∧ ∀ n,
      let y : ℝ := solve B D R A k d τ n
      let q := field M Y Z b a y
      1 < y ∧ WeakSystem q φ ∧
      (∀ e, (∑ i, q.eight φ e i) = e.stopped + q.outflow φ - q.reversible φ) ∧
      ∀ δ x p, 1 < x → Onset.Closed (wave x) M Y Z b a δ p → signal k p = d →
        ∀ e, |x-y| + ∑ i, |p.eight φ e i - q.eight φ e i| < τ := by
  have hk' : (0:ℝ) ≤ k := by exact_mod_cast hk
  have hd' : (1:ℝ)/2 < d := by simpa using (Rat.cast_lt (K := ℝ)).mpr hd
  obtain ⟨hx,hd₀⟩ := recover_spec hk' hd'
  have hp := canonical M Y Z hb ha hx
  obtain ⟨B,D,R,A,h,hR,hw,hA⟩ := rational_inputs Y Z t
  refine ⟨⟨_,_,hp,(measured M Y Z hb ha hM hp k).trans hd₀⟩,B,D,R,A,h,hR,hw,hA,?_⟩
  intro n y q
  have hy := (solve_inside B D R A n hk hd hτ).1
  have hq := (canonical M Y Z hb ha hy).2
  exact ⟨hy,(hq.tests φ t).2,balanced M Y Z hq t,fun _ _ _ hu hv hs e =>
    (solve_spec hb ha hM h hR hw hA hk hd hτ hu hv hs n e).2.2.2⟩

/-- An independent quadrature allowance may be added once, after the
Mach and readout contributions have been separated. -/
theorem with_quadrature {B D R A ε y : ℚ} {x δ : ℝ} {p : Active.Mixed}
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M) (t : Envelope φ B D)
    (hR : 0 ≤ R) (hw : tsupport φ ⊆ closedBall (0 : X) R) (hA : (|Z|+|Y|)*R ≤ A)
    (hk : 0 ≤ k) (hx : 1 < x) (hy : 1 < y)
    (hp : Onset.Closed (wave x) M Y Z b a δ p) (hz : |signal k p-d| ≤ ε)
    (n : ℕ) (e f : Readouts) (i : Fin 8) {value η : ℝ}
    (hq : |(field M Y Z b a y).eight φ f i - value| ≤ η) :
    |p.eight φ e i - value| ≤
      (errorBar B D R A k d ε y n i : ℝ) + |reading e i - reading f i| + η :=
  (abs_sub_le _ _ _).trans (add_le_add
    (rational_error hb ha hM t hR hw hA hk hx hy hp hz n e f i) hq)

end

end Kasumi.Drive.Heating
end

#print axioms Kasumi.Drive.Heating.coordinate_bound
#print axioms Kasumi.Drive.Heating.support_box
#print axioms Kasumi.Drive.Heating.footprint_box
#print axioms Kasumi.Drive.Heating.cube_volume
#print axioms Kasumi.Drive.Heating.area_box
#print axioms Kasumi.Drive.Heating.exp_majorant
#print axioms Kasumi.Drive.Heating.gains_majorized
#print axioms Kasumi.Drive.Heating.estimate_cast
#print axioms Kasumi.Drive.Heating.exp_cap
#print axioms Kasumi.Drive.Heating.rational_bound
#print axioms Kasumi.Drive.Heating.residual_cast
#print axioms Kasumi.Drive.Heating.rational_error
#print axioms Kasumi.Drive.Heating.amplification_pos
#print axioms Kasumi.Drive.Heating.tolerance_pos
#print axioms Kasumi.Drive.Heating.solve_inside
#print axioms Kasumi.Drive.Heating.solve_distance
#print axioms Kasumi.Drive.Heating.solve_sum
#print axioms Kasumi.Drive.Heating.solve_spec
#print axioms Kasumi.Drive.Heating.rational_inputs
#print axioms Kasumi.Drive.Heating.finite
#print axioms Kasumi.Drive.Heating.with_quadrature
