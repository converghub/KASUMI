import FiniteWidthScale

/-! Exact changes of variables for both directions of the finite-width constraint. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic

theorem unit_range (hd : d∈Ioo (0:ℝ) 1) (hx : 0≤x) (hxy : x≤y)
    (hy : y≤edge (ratio d)) (hw : y-x≤1) :
    0≤d*x ∧ d*x≤d*y ∧ d*y≤1 ∧ d*y-d*x≤d :=
  ⟨mul_nonneg hd.1.le hx,mul_le_mul_of_nonneg_left hxy hd.1.le,
    (mul_le_mul_of_nonneg_left hy hd.1.le).trans_eq (edge_scaled hd),
    by rw [←mul_sub];exact mul_le_of_le_one_right hd.1.le hw⟩

theorem unit_inverse (hd : d∈Ioo (0:ℝ) 1) (hx : 0≤x) (hxy : x≤y)
    (hy : y≤1) (hw : y-x≤d) :
    0≤x/d ∧ x/d≤y/d ∧ y/d≤edge (ratio d) ∧ y/d-x/d≤1 :=
  ⟨div_nonneg hx hd.1.le,div_le_div_of_nonneg_right hxy hd.1.le,
    (div_le_iff₀' hd.1).mpr (hy.trans_eq (edge_scaled hd).symm),
    by rw [←sub_div,div_le_one hd.1];exact hw⟩

theorem rescale_increment (hd : d∈Ioo (0:ℝ) 1) (n : ℕ) (p : ℝ[X]) (x y : ℝ) :
    |(rescale n d p).eval y-(rescale n d p).eval x|=
      |p.eval (d*y)-p.eval (d*x)|/amount n d := by
  simp only [rescale,eval_mul,eval_C,value_zoom,←mul_sub,abs_mul,abs_div,sign_abs,
    abs_of_pos (amount_pos hd n)]
  ring

theorem rescale_budget (hd : d∈Ioo (0:ℝ) 1) (n : ℕ) (p : ℝ[X]) :
    Budget p 1 d (amount n d) ↔ Budget (rescale n d p) (edge (ratio d)) 1 1 := by
  constructor
  · intro h x y hx hxy hy hw
    obtain ⟨ha,hb,hc,he⟩ := unit_range hd hx hxy hy hw
    rw [rescale_increment hd,div_le_one (amount_pos hd _)]
    exact h _ _ ha hb hc he
  intro h x y hx hxy hy hw
  obtain ⟨ha,hb,hc,he⟩ := unit_inverse hd hx hxy hy hw
  have hu := h _ _ ha hb hc he
  rwa [rescale_increment hd,div_le_one (amount_pos hd _),mul_div_cancel₀ _ hd.1.ne',
    mul_div_cancel₀ _ hd.1.ne'] at hu

theorem designed (hd : d∈Ioo (0:ℝ) 1) (n : ℕ) :
    rescale n d (design n d)=potential n (ratio d) := by
  apply Polynomial.funext
  intro x
  simp only [rescale,design,eval_mul,eval_C,value_zoom,inv_mul_cancel_left₀ hd.1.ne']
  rw [←mul_assoc,div_mul_eq_mul_div,←mul_assoc,sign_pair,one_mul,
    div_self (amount_pos hd n).ne',one_mul]

theorem designed_iff (hn : 1≤n) (hd : d∈Ioo (0:ℝ) 1) :
    Budget (design n d) 1 d (amount n d) ↔ Eligible n d := by
  rw [rescale_budget hd,designed hd,unit_sharp hn (ratio_pos hd),Eligible,and_iff_right hd]

theorem design_hit (hd : d∈Ioo (0:ℝ) 1) (n : ℕ) :
    |(design n d).eval d-(design n d).eval 0|=amount n d := by
  have hh := rescale_increment hd n (design n d) 0 1
  rw [designed hd,field_total,abs_one,mul_one,mul_zero,eq_div_iff (amount_pos hd n).ne',
    one_mul] at hh
  exact hh.symm

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.unit_range
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.unit_inverse
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.rescale_increment
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.rescale_budget
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.designed
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.designed_iff
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.design_hit
