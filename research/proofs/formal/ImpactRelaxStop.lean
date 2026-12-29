import ImpactRelaxTube

/-! A genuine inexact solve. Starting from the old velocity, take a
fraction 1−ε of the backward Euler correction, then stop. The unsolved
fraction is allowed to vary with the step size. -/
noncomputable section
namespace Kasumi.Impact.Relax
open CompareFV FaceHeat FVTube

def factor (h ε : ℝ) := (1+ε*h)/(1+h)
def stopped (u h ε : ℝ) (i : ℕ) := u * (factor h ε)^i
def fraction (h : ℝ) := h/(1+h)

variable {u h ε : ℝ} {N : ℕ}

theorem factor_bound (hh : 0 < h) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    0 < factor h ε ∧ factor h ε ≤ 1 := by
  unfold factor
  refine ⟨by positivity,(div_le_one (by positivity : 0 < 1+h)).mpr ?_⟩
  exact add_le_add_left (mul_le_of_le_one_left hh.le he') _

theorem step_stop (u h ε : ℝ) (i : ℕ) :
    stopped u h ε (i+1) = stopped u h ε i * factor h ε := by
  simp only [stopped,pow_succ,mul_assoc]

theorem fraction_step (u : ℝ) (hh : 0 < h) (ε : ℝ) (i : ℕ) :
    stopped u h ε (i+1) = ε * stopped u h ε i + (1-ε) * (stopped u h ε i / (1+h)) := by
  rw [step_stop,factor]
  field_simp
  ring

theorem residual_stop (u : ℝ) (hh : 0 < h) (ε : ℝ) (i : ℕ) :
    residual h (stopped u h ε i) (stopped u h ε (i+1)) = ε*h*stopped u h ε i := by
  rw [residual,step_stop,factor]
  field_simp
  ring

theorem stopped_bounds (hu : 0 < u) (hh : 0 < h) (he : 0 ≤ ε) (he' : ε ≤ 1) (i : ℕ) :
    0 < stopped u h ε i ∧ stopped u h ε i ≤ u := by
  obtain ⟨hp,hq⟩ := factor_bound hh he he'
  exact ⟨mul_pos hu (pow_pos hp _),mul_le_of_le_one_right hu.le (pow_le_one₀ hp.le hq)⟩

theorem admissible_stop (hu : 0 < u) (hh : 0 < h) (he : 0 ≤ ε) (he' : ε ≤ 1) (n : ℕ) :
    Admissible u (stopped u h ε) n := by
  refine ⟨by simp [stopped],fun i _ => ?_⟩
  obtain ⟨hp,hq⟩ := stopped_bounds hu hh he he' i
  rwa [abs_of_pos hp]

theorem stopped_lag (hu : 0 < u) (hh : 0 < h) (he : 0 < ε) (hn : 0 < N) :
    be u h N < stopped u h ε N := by
  have hlt : (1+h)⁻¹ < factor h ε := by
    rw [←one_div,factor]
    exact div_lt_div_of_pos_right (lt_add_of_pos_right _ (mul_pos he hh)) (by positivity)
  rw [be,stopped,div_eq_mul_inv,←inv_pow]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt (by positivity) hn.ne') hu

theorem width_mono {b : ℝ} (hb : |b| ≤ u) : width b ≤ width u := by
  have hs : b^2 ≤ u^2 := sq_le_sq.mpr (hb.trans (le_abs_self _))
  exact Real.sqrt_le_sqrt (by linarith only [hs])

theorem local_cost (hu : 0 < u) (hh : 0 < h) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (n i : ℕ) :
    cost (stopped u h ε n) h (stopped u h ε i) (stopped u h ε (i+1)) ≤
      width u * (u*(h+ε)) := by
  let w := stopped u h ε
  have hp : 0 < w i := (stopped_bounds hu hh he he' i).1
  have hq : w i ≤ u := (stopped_bounds hu hh he he' i).2
  have hr : w (i+1) ≤ u := (stopped_bounds hu hh he he' (i+1)).2
  have mono : w (i+1) ≤ w i := by
    unfold w
    rw [step_stop]
    exact mul_le_of_le_one_right hp.le (factor_bound hh he he').2
  have r : residual h (w i) (w (i+1)) = ε*h*w i := residual_stop u hh ε i
  have ep : 0 ≤ ε*h*w i := by positivity
  have step : |w (i+1) - w i| ≤ h*u := by
    rw [abs_of_nonpos (sub_nonpos.mpr mono)]
    unfold residual at r
    linarith only [r,ep,mul_le_mul_of_nonneg_left hr hh.le]
  have unit : |residual h (w i) (w (i+1))| / h ≤ ε*u := by
    rw [r,abs_of_nonneg ep,div_le_iff₀ hh]
    linarith only [mul_le_mul_of_nonneg_left hq (mul_nonneg he hh.le)]
  have hb := width_mono ((admissible_stop hu hh he he' n).2 n le_rfl)
  unfold cost
  refine mul_le_mul hb ?_ (by positivity) (width_pos _).le
  exact (add_le_add step unit).trans_eq (by ring)

theorem controlled_stop (hu : 0 < u) (hh : 0 < h) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hs : width u * (u*(h+ε)) ≤ 1) (n : ℕ) : Controlled h (stopped u h ε) n :=
  fun i _ => (local_cost hu hh he he' n i).trans hs

theorem fraction_bounds (hh : 0 < h) :
    0 < fraction h ∧ fraction h < 1 ∧ fraction h ≤ h := by
  unfold fraction
  exact ⟨by positivity,(div_lt_one (by positivity : 0 < 1+h)).mpr (by linarith),
    div_le_self hh.le (le_add_of_nonneg_right hh.le)⟩

theorem controlled_fraction (hu : 0 < u) (hh : 0 < h)
    (hs : 2 * width u * u * h ≤ 1) (n : ℕ) : Controlled h (stopped u h (fraction h)) n := by
  obtain ⟨hp,hq,hr⟩ := fraction_bounds hh
  refine controlled_stop hu hh hp.le hq.le ?_ n
  linarith only [hs,mul_le_mul_of_nonneg_left hr (mul_pos (width_pos u) hu).le]

theorem witness (a : ℝ) (hu : 0 < u) (hh : 0 < h)
    (hs : 2 * width u * u * h ≤ 1) (n : ℕ) :
    let w := stopped u h (fraction h)
    Trial gas scheme (curve u a) (grid a h) (track u (be u h)) (track u w)
      n a (grid a h n) ∧
    Checked gas scheme (grid a h) n (track u w) (plan u) ∧
    ∀ i < n, 0 < residual h (w i) (w (i+1)) := by
  intro w
  obtain ⟨hp,hq,_⟩ := fraction_bounds hh
  refine ⟨trial a hu hh (admissible_stop hu hh hp.le hq.le _),
    checked u a hh (controlled_fraction hu hh hs n),fun i _ => ?_⟩
  unfold w
  rw [residual_stop _ hh]
  exact mul_pos (mul_pos hp hh) (stopped_bounds hu hh hp.le hq.le i).1

end Kasumi.Impact.Relax
#print axioms Kasumi.Impact.Relax.factor_bound
#print axioms Kasumi.Impact.Relax.step_stop
#print axioms Kasumi.Impact.Relax.fraction_step
#print axioms Kasumi.Impact.Relax.residual_stop
#print axioms Kasumi.Impact.Relax.stopped_bounds
#print axioms Kasumi.Impact.Relax.admissible_stop
#print axioms Kasumi.Impact.Relax.stopped_lag
#print axioms Kasumi.Impact.Relax.width_mono
#print axioms Kasumi.Impact.Relax.local_cost
#print axioms Kasumi.Impact.Relax.controlled_stop
#print axioms Kasumi.Impact.Relax.fraction_bounds
#print axioms Kasumi.Impact.Relax.controlled_fraction
#print axioms Kasumi.Impact.Relax.witness
