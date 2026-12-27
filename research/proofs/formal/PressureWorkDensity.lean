import PressureWorkRows

/-! Six incident faces and the harmonic coefficient imply the two diagonal caps used in the integer verifier. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

def Harmonic (rho : Vec V) :=
  (∀ i, 0 < rho i) ∧ ∀ e, g.w e=2/(rho (g.src e)+rho (g.dst e))

variable {rho : Vec V} (hh : Harmonic g rho)

include hh in
omit [Fintype V] [Fintype E] in
theorem inv_weight (e : E) : R g e=(rho (g.src e)+rho (g.dst e))/2 := by
  rw [R,hh.2,inv_div]

include hh in
omit [Fintype V] [Fintype E] in
theorem endpoint_weight (e : E) (i : V) :
    incident g e i*g.w e*rho i ≤ incident g e i*2 := by
  rw [hh.2 e,mul_assoc]
  have hs := hh.1 (g.src e)
  have ht := hh.1 (g.dst e)
  by_cases hi : g.src e=i ∨ g.dst e=i
  · apply mul_le_mul_of_nonneg_left _ (incident_nn ..)
    rw [div_mul_eq_mul_div,div_le_iff₀ (add_pos hs ht)]
    rcases hi with rfl|rfl <;> linarith
  rw [not_or] at hi
  simp [incident,hi.1,hi.2]

variable (h6 : ∀ i, degree g i ≤ 6)

include hh h6 in
omit [Fintype V] in
theorem rho_bound {m s : ℝ} (h₁ : ∀ i, rho i ≤ m) (h₂ : ∀ i, g.s i ≤ s) (i : V) :
    row g i*rho i ≤ 12+m*s := by
  rw [row,add_mul,sum_mul,mul_comm (g.s i)]
  refine add_le_add ?_ (mul_le_mul (h₁ i) (h₂ i) (g.nn i) ((hh.1 i).le.trans (h₁ i)))
  apply le_trans (sum_le_sum (s := univ) (fun e _ => endpoint_weight g hh e i))
  rw [←sum_mul,←degree]
  linarith only [h6 i]

include hh h6 in
omit [Fintype V] in
theorem max_row {m s : ℝ} (hm : 0 < m) (h₁ : ∀ i, m ≤ rho i)
    (h₂ : ∀ i, g.s i ≤ s) (i : V) :
    row g i ≤ 6/m+s := by
  refine add_le_add ?_ (h₂ i)
  have he (e : E) : incident g e i*g.w e ≤ incident g e i*(1/m) := by
    rw [hh.2]
    apply mul_le_mul_of_nonneg_left _ (incident_nn ..)
    rw [div_le_div_iff₀ (add_pos (hh.1 _) (hh.1 _)) hm]
    linarith only [h₁ (g.src e),h₁ (g.dst e)]
  apply le_trans (sum_le_sum (s := univ) (fun e _ => he e))
  rw [←sum_mul,←degree,mul_one_div]
  exact div_le_div_of_nonneg_right (h6 i) hm.le

include h6 in
omit [Fintype V] in
theorem six {d : Vec E} {δ : ℝ} (hn : 0 ≤ δ) (hd : ∀ e, |d e| ≤ δ) (i : V) :
    |B g d i| ≤ 6*δ := by
  rw [net]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (b := ∑ e, incident g e i*δ)
  · refine sum_le_sum fun e _ => ?_
    rw [abs_mul]
    exact mul_le_mul (signed_incidence ..) (hd e) (abs_nonneg _) (incident_nn ..)
  rw [←sum_mul,←degree]
  exact mul_le_mul_of_nonneg_right (h6 i) hn

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.inv_weight
#print axioms Kasumi.PressureWork.endpoint_weight
#print axioms Kasumi.PressureWork.rho_bound
#print axioms Kasumi.PressureWork.max_row
#print axioms Kasumi.PressureWork.six
