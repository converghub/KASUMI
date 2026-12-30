import ImpactDesignRecover

/-! Deterministic bounds handle two error scales and any dependence among the observations. -/
noncomputable section
namespace Kasumi.Impact.Port.Design
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Atlas.Cylinder (meshStep)
variable {T h b c z u v p r t : ℝ} {m n j k : ℕ} {x y : Heat}

theorem control (hT : 0 < T) (hp : 0 < p) (hr : 0 ≤ r)
    (h : ∀ i, |system T p x i| ≤ charge t r (plan T i)) : Control p t r x := by
  have h₀ : |system T p x 0| ≤ t := h 0
  have h₁ : |system T p x 1| ≤ t := h 1
  have hd : |distribution x| ≤ 2*t/p := by
    rw [←decode_sum hp T,abs_div,abs_of_pos hp]
    apply div_le_div_of_nonneg_right _ hp.le
    exact (abs_sub _ _).trans (by linarith only [h₀,h₁])
  have ha (i : Fin 3) : |trial T x i| ≤ r := by
    rw [←on_trial hT p]
    fin_cases i
    · exact h 2
    · exact h 3
    exact h 4
  have H := schedule hT
  obtain ⟨hw,hs⟩ := one_step (D:=x 1) (S:=x 3) H (ha 0) (ha 1)
  have hb := combined_price (D:=x 1) (F:=x 2) (S:=x 3) H (ha 0) (ha 1) (ha 2)
  refine ⟨?_,hw.trans ?_,liquid_price H hr hw hs (ha 2),hs,?_⟩
  · change |x 0+distribution x| ≤ t at h₀
    rw [abs_le] at hd h₀ ⊢
    constructor <;> linarith only [hd.1,hd.2,h₀.1,h₀.2]
  · rw [div_le_iff₀ (gap_pos H)]
    linarith only [mul_le_mul_of_nonneg_left H.spread hr]
  rw [abs_le] at hd hb ⊢
  unfold distribution at hd
  constructor <;> linarith only [hd.1,hd.2,hb.1,hb.2]

theorem controlled_error (hT : 0 < T) (hp : 0 < p) (hr : 0 ≤ r)
    (hy : ∀ i, |y i-design T p x i| ≤ charge t r (plan T i)) :
    Control p t r (solve T p y-x) := by
  apply control hT hp hr
  rw [map_sub,system_solve hT hp]
  exact hy

theorem signed_bound {a s : ℝ} (hs : |a| ≤ 1) (hh : |b| ≤ s) : |a*b| ≤ s := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans hh

theorem weight_abs {a : ℝ} (hs : 0 < a ∧ a ≤ 1) : |a| ≤ 1 := (abs_of_pos hs.1).le.trans hs.2

end Kasumi.Impact.Port.Design
#print axioms Kasumi.Impact.Port.Design.control
#print axioms Kasumi.Impact.Port.Design.controlled_error
#print axioms Kasumi.Impact.Port.Design.signed_bound
#print axioms Kasumi.Impact.Port.Design.weight_abs
