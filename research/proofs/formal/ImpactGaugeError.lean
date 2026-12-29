import ImpactGaugeProject
import ImpactStiffSecant

/-! A posteriori pressure error on both sides of the inverse set. Every
feasible exponent survives. Conversely, for *every physical point* in a
surviving outer cell, the pressure miss of each test is bounded by the
larger of two errors: outward rounding of algebraic cuts and unresolved
velocity signs on retained leaves. No injectivity of the receiver is used. -/
noncomputable section
namespace Kasumi.Impact.Gauge
open Set Echo

def miss (o : Shot) (a : Fluid) (t : Test) :=
  if t.above then t.x - (incident o a).star t.load else (incident o a).star t.load - t.x

def pressureFactor (o : Shot) (t : Test) :=
  if t.x ≤ 0 then stiffRise o - t.x else 2*t.load.Z (max t.x (stiffRise o))

def testError (o : Shot) (t : Test) (d r : ℝ) :=
  max (pressureFactor o t * d) (stiffForward o * max 0 (stiffMargin o t.load) * r)

variable {o : Shot} {a b : Fluid} {t : Test} {tests : List Test} {available : Test → Bool}
variable {bs cs : List Cell} {x d r : ℝ}

theorem miss_iff (o : Shot) (a : Fluid) (t : Test) : miss o a t ≤ 0 ↔ meets o a t := by
  unfold miss meets
  split <;> exact sub_nonpos

theorem pressure_factor_positive (o : Shot) (t : Test) : 0 < pressureFactor o t := by
  have hp := o.rise.trans (stiff_rise_gt o)
  rw [pressureFactor]
  split
  next h => exact sub_pos.mpr (h.trans_lt hp)
  next => exact mul_pos zero_lt_two (t.load.Z_pos (hp.le.trans (le_max_right _ _)))

theorem margin_error (ha : Fits o a) (L : Load) (hx : 0 < x) :
    |x-(incident o a).star L| ≤ 2*L.Z (max x (stiffRise o)) * |margin o L x a.g.γ| := by
  rw [margin_residual ha L hx,abs_neg]
  exact (L.absolute hx.le ((incident o a).star_pos L).le).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left
      (L.Z_mono (max_le_max le_rfl (stiff_cap ha L))) zero_le_two)
      ((incident o a).velocity_error L hx.le) (abs_nonneg _)
      (mul_nonneg zero_le_two (Real.sqrt_nonneg _)))

theorem score_error (ha : Fits o a) (hd : 0 ≤ d) (h : -d ≤ score o t a.g.γ) :
    miss o a t ≤ pressureFactor o t * d := by
  rcases le_or_gt 0 (score o t a.g.γ) with he|he
  · exact ((miss_iff o a t).mpr ((meets_iff ha t).mpr he)).trans
      (mul_nonneg (pressure_factor_positive o t).le hd)
  rcases le_or_gt t.x 0 with hx|hx
  · have hp := pressure_factor_positive o t
    simp only [pressureFactor,if_pos hx] at hp ⊢
    cases hb : t.above
    · have h₁ : 1 ≤ d := by
        simp only [score,if_pos hx,orient,hb,Bool.false_eq_true,if_false,neg_le_neg_iff] at h
        exact h
      rw [miss,hb,if_neg (by decide : false ≠ true)]
      exact (sub_le_sub_right (stiff_cap ha t.load) t.x).trans (le_mul_of_one_le_right hp.le h₁)
    · norm_num [score,hx,orient,hb] at he
  have hu : |margin o t.load t.x a.g.γ| ≤ d := by
    have hk : |score o t a.g.γ| = |margin o t.load t.x a.g.γ| := by
      cases hb : t.above <;> simp [score,orient,hb,not_le.mpr hx]
    rw [←hk,abs_of_neg he]
    exact neg_le.mp h
  have hk : miss o a t ≤ |t.x-(incident o a).star t.load| := by
    rw [miss]
    split
    · exact le_abs_self _
    · rw [abs_sub_comm]
      exact le_abs_self _
  have hp := pressure_factor_positive o t
  rw [pressureFactor,if_neg (not_le.mpr hx)] at hp ⊢
  exact hk.trans ((margin_error ha t.load hx).trans (mul_le_mul_of_nonneg_left hu hp.le))

theorem reference_miss (o : Shot) (a : Fluid) (h : meets o b t) :
    miss o a t ≤ |(incident o a).star t.load-(incident o b).star t.load| := by
  unfold miss meets at *
  by_cases he : t.above = true <;> simp only [he,if_pos,if_neg] at h ⊢
  · rw [abs_sub_comm]
    exact (sub_le_sub_right h _).trans (le_abs_self _)
  · exact (sub_le_sub_left h _).trans (le_abs_self _)

theorem projecting_error (ha : Fits o a) (hb : Fits o b) (hr : |a.g.γ-b.g.γ| ≤ r)
    (hs : o.Z < t.load.Z o.d) (h : meets o b t) :
    miss o a t ≤ stiffForward o * max 0 (stiffMargin o t.load) * r := by
  rw [max_eq_right (stiff_margin_pos hs).le]
  exact (reference_miss o a h).trans ((stiff_forward ha hb hs).trans
    (mul_le_mul_of_nonneg_left hr (mul_pos (stiff_forward_pos o) (stiff_margin_pos hs)).le))

theorem restrict_error (h : Restrict o available tests bs cs d) (ha : Fits o a)
    (hc : covers cs a.g.γ) (ht : t ∈ tests)
    (hr : rounding (reduceTests o available tests) a.g.γ ≤ r) :
    miss o a t ≤ testError o t d r := by
  have hl : live o (reduceTests o available tests) := by
    cases h with
    | empty => simp [covers] at hc
    | run k _ _ _ => exact k
  obtain ⟨_,hd,hp⟩ := restrict_residual h ha.allowed hc
  obtain ⟨g,hg,hi,hw⟩ := project ha.allowed ((live_iff o available tests).mp hl)
  rcases reduce_partition hi ht with hm|hm|⟨hs,hm⟩
  · exact (score_error ha hd (hp t hm)).trans (le_max_left _ _)
  · have hs := decide_rule o available t ha.allowed
    rw [hm] at hs
    exact (score_error ha hd ((neg_nonpos.mpr hd).trans (hs.mp trivial))).trans (le_max_left _ _)
  · have hz := (decide_rule o available t hg).mp hm
    have hu := (meets_iff (Shot.fits hg) t).mpr hz
    exact (projecting_error ha (Shot.fits hg) (hw.trans hr) hs hu).trans (le_max_right _ _)

theorem restrict_exact (h : Restrict o available tests bs cs 0) (ha : Fits o a)
    (hr : rounding (reduceTests o available tests) a.g.γ = 0) :
    covers cs a.g.γ ↔ covers bs a.g.γ ∧ ∀ t ∈ tests, meets o a t := by
  constructor
  · intro hc
    refine ⟨(restrict_residual h ha.allowed hc).1,fun t ht => (miss_iff o a t).mp ?_⟩
    simpa [testError] using restrict_error h ha hc ht hr.le
  · rintro ⟨hb,ht⟩
    exact restrict_cover h ((compatible_iff o tests a.g.γ).mpr ⟨a,ha,rfl,ht⟩) hb

end Kasumi.Impact.Gauge
#print axioms Kasumi.Impact.Gauge.miss_iff
#print axioms Kasumi.Impact.Gauge.pressure_factor_positive
#print axioms Kasumi.Impact.Gauge.margin_error
#print axioms Kasumi.Impact.Gauge.score_error
#print axioms Kasumi.Impact.Gauge.reference_miss
#print axioms Kasumi.Impact.Gauge.projecting_error
#print axioms Kasumi.Impact.Gauge.restrict_error
#print axioms Kasumi.Impact.Gauge.restrict_exact
