import reaction_row

/-! A single incidence operator sends face states to strains, relative
velocities and inlet speeds. Its transpose returns all impulses. -/
noncomputable section
namespace Kasumi.Reaction
open Finset

structure Grid (I R : Type) where
  mass : I → ℝ
  lower : ℝ
  positive : 0 < lower
  bound : ∀ i, lower ≤ mass i
  B : R → I → ℝ
  law : R → Law

namespace Grid
variable {I R : Type} [Fintype I] [Fintype R] (g : Grid I R)

def applyB (x : I → ℝ) (j : R) := ∑ i, g.B j i * x i
def pull (f : R → ℝ) (i : I) := ∑ j, g.B j i * f j

def shift (h : ℝ) (x w : I → ℝ) := x + h • w
def reflect (v w : I → ℝ) := (2 : ℝ) • w - v

def stress (h : ℝ) (x w : I → ℝ) (j : R) :=
  (g.law j).force h (g.applyB x j) (g.applyB w j)

def residual (h : ℝ) (x v w : I → ℝ) (i : I) :=
  2*g.mass i * (w i-v i) + h * g.pull (g.stress h x w) i

def action (h : ℝ) (x v w : I → ℝ) :=
  (∑ i, g.mass i * (w i-v i)^2) +
    h * ∑ j, (g.law j).potential h (g.applyB x j) (g.applyB w j)

omit [Fintype R] in
theorem shift_row (t : ℝ) (x w : I → ℝ) (j : R) :
    g.applyB (x+t • w) j = g.applyB x j + t * g.applyB w j := by
  simp only [applyB,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
  simp only [mul_left_comm t]

omit [Fintype R] in
theorem difference (x w : I → ℝ) (j : R) :
    g.applyB (x-w) j = g.applyB x j - g.applyB w j := by
  simp only [applyB,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem transpose_work (f : R → ℝ) (y : I → ℝ) :
    (∑ i, g.pull f i * y i) = ∑ j, f j * g.applyB y j := by
  simp only [pull,applyB,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem action_cont (h : ℝ) (x v : I → ℝ) : Continuous (g.action h x v) := by
  have ha (j : R) : Continuous (g.law j |>.potential h (g.applyB x j)) :=
    continuous_iff_continuousAt.mpr fun z => ((g.law j).potential_rate _ _ z).continuousAt
  have hb (j : R) : Continuous (fun w => g.applyB w j) := by
    unfold applyB
    fun_prop
  unfold action
  exact (show Continuous (fun w : I → ℝ => ∑ i, g.mass i * (w i-v i)^2) by fun_prop).add
    (continuous_const.mul (continuous_finset_sum _ fun j _ => (ha j).comp (hb j)))

theorem action_line (h : ℝ) (x v w y : I → ℝ) :
    HasDerivAt (fun t : ℝ => g.action h x v (w + t • y))
      (∑ i, g.residual h x v w i * y i) 0 := by
  have hr (i : I) : HasDerivAt (fun t : ℝ => g.mass i * ((w+t • y) i - v i)^2)
      (2 * g.mass i * (w i - v i) * y i) 0 := by
    refine ((((((hasDerivAt_id' (0:ℝ)).mul_const (y i)).const_add
      (w i)).sub_const (v i)).pow 2).const_mul (g.mass i)).congr_deriv ?_
    norm_num
    ring
  have hp (j : R) : HasDerivAt (fun t : ℝ =>
      (g.law j).potential h (g.applyB x j) (g.applyB (w + t • y) j))
        (g.stress h x w j * g.applyB y j) 0 := by
    have hd : HasDerivAt (fun t : ℝ => g.applyB (w+t • y) j) (g.applyB y j) 0 := by
      simp only [shift_row]
      simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (g.applyB y j)).const_add (g.applyB w j))
    simpa only [zero_smul,add_zero,stress,Function.comp_def] using
      (((g.law j).potential_rate h (g.applyB x j) _).comp 0 hd)
  refine ((HasDerivAt.sum (u := univ) fun i _ => hr i).add
    ((HasDerivAt.sum (u := univ) fun j _ => hp j).const_mul h)).congr_deriv ?_
  simp only [residual,add_mul,sum_add_distrib,← transpose_work,← mul_assoc,mul_sum]

theorem stress_mono {h : ℝ} (hh : 0 < h) (x w y : I → ℝ) :
    0 ≤ ∑ i, (g.pull (g.stress h x w) i - g.pull (g.stress h x y) i) * (w i - y i) := by
  simp only [sub_mul,sum_sub_distrib]
  change 0 ≤ (∑ i, g.pull (g.stress h x w) i * (w-y) i) -
    ∑ i, g.pull (g.stress h x y) i * (w-y) i
  rw [transpose_work,transpose_work,← sum_sub_distrib]
  refine sum_nonneg fun j _ => ?_
  rw [← sub_mul,difference]
  have hm := (g.law j).force_mono hh (g.applyB x j)
  rcases le_total (g.applyB w j) (g.applyB y j) with he|he
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm he)) (sub_nonpos.mpr he)
  · exact mul_nonneg (sub_nonneg.mpr (hm he)) (sub_nonneg.mpr he)

theorem strong {h : ℝ} (hh : 0 < h) (x v w y : I → ℝ) :
    2*g.lower * (∑ i, (w i-y i)^2) ≤
      ∑ i, (g.residual h x v w i - g.residual h x v y i) * (w i-y i) := by
  have he (i : I) : (g.residual h x v w i - g.residual h x v y i) * (w i-y i) =
      2*g.mass i*(w i-y i)^2 +
        h * ((g.pull (g.stress h x w) i - g.pull (g.stress h x y) i) * (w i-y i)) := by
    unfold residual
    ring
  simp only [he,sum_add_distrib,← mul_sum]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg hh.le (g.stress_mono hh x w y))
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (g.bound i) (by norm_num)) (sq_nonneg _)

end Grid
end Kasumi.Reaction
end
#print axioms Kasumi.Reaction.Grid.shift_row
#print axioms Kasumi.Reaction.Grid.difference
#print axioms Kasumi.Reaction.Grid.transpose_work
#print axioms Kasumi.Reaction.Grid.action_cont
#print axioms Kasumi.Reaction.Grid.action_line
#print axioms Kasumi.Reaction.Grid.stress_mono
#print axioms Kasumi.Reaction.Grid.strong
