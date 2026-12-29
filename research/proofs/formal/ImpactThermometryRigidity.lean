import ImpactThermometryExact
import ImpactThermometryCurve

/-! All optimal full-temperature estimates have the same value and derivative
at the worst reading, even without any regularity assumption on the decoder. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Thermometer
open Filter Set
open scoped Topology

variable {g : ℝ → ℝ} {T : ℝ}

theorem exact_contact (he : ExactBound g (179/24)) (ht : 0 < T) (hm : T ≤ 7/4) :
    |g T - exactQuote T| ≤ (T-7/6)^2 := by
  obtain ⟨hl,hh⟩ := exact_local ht hm he
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (T-7/6)]

theorem exact_derivative (he : ExactBound g (179/24)) :
    HasDerivAt g (19/6) (7/6) := by
  rw [hasDerivAt_iff_tendsto_slope,slope_fun_def_field,Metric.tendsto_nhds]
  intro ε hε
  have hb : Ioo (0:ℝ) (7/4) ∈ 𝓝 (7/6 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hb,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hε)] with t hn ht hδ
  have hn' := sub_ne_zero.mpr (show t ≠ 7/6 from hn)
  have hd := abs_pos.mpr hn'
  have hs : |t-7/6| < ε := by rwa [←Real.dist_eq]
  have hid : (g t-g (7/6))/(t-7/6)-19/6 = (g t-exactQuote t)/(t-7/6) := by
    rw [exact_value he,exactQuote]
    rw [eq_div_iff hn',sub_mul,div_mul_cancel₀ _ hn']
    ring
  rw [Real.dist_eq,hid,abs_div,div_lt_iff₀ hd]
  refine (exact_contact he ht.1 ht.2.le).trans_lt ?_
  rw [←sq_abs,sq]
  exact mul_lt_mul_of_pos_right hs hd

theorem affine_unique (a b : ℝ) :
    ExactBound (fun t => a+b*t) (179/24) ↔ a = 563/18 ∧ b = 19/6 := by
  constructor
  · intro he
    have hd : HasDerivAt (fun t => a+b*t) b (7/6) := by
      simpa using (((hasDerivAt_id' (7/6 : ℝ)).const_mul b).const_add a)
    have hb := hd.unique (exact_derivative he)
    exact ⟨by linarith [exact_value he],hb⟩
  rintro ⟨rfl,rfl⟩
  rw [show (fun t : ℝ => 563/18+19/6*t) = exactQuote by funext t; unfold exactQuote; ring]
  exact best_exact

theorem strict_improvement : 179/24 < bitRadius ∧ bitRadius < 327/32 := by
  rw [bit_closed_form]
  constructor <;> nlinarith [Real.sqrt_nonneg 658,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 658)]

end Kasumi.Impact.Envelope.Thermometer
#print axioms Kasumi.Impact.Envelope.Thermometer.exact_contact
#print axioms Kasumi.Impact.Envelope.Thermometer.exact_derivative
#print axioms Kasumi.Impact.Envelope.Thermometer.affine_unique
#print axioms Kasumi.Impact.Envelope.Thermometer.strict_improvement
