import FiniteWidthInterior
import FiniteWidthJet

/-! The endpoint polynomial decreases strictly until the first two node windows meet. Before the first node the field is decreasing and convex. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

theorem turn (hn : 1≤n) (hr : 0<r) (h : clear n r) :
    (derivative (threshold n)).eval r<0 := by
  obtain ⟨f,hf,hs⟩ := motion_real hr h
  have h₁ : f 0<1 := by simpa only [node_zero,zero_add] using (hs 0 hn).2
  have h₂ : ∀ i∈(Finset.range n).erase 0, 0<f i-1 := by
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_erase.mp hi
    have hg := spaced h hr (Nat.pos_of_ne_zero hi₁) (mem_range.mp hi₂).le
    rw [node_zero,zero_add] at hg
    exact sub_pos.mpr (hg.trans_lt (hs i (mem_range.mp hi₂)).1)
  have hp := Finset.prod_pos h₂
  apply neg_of_mul_neg_right _ hr.le
  rw [←motion_endpoint,reversed_product hf,motion_top hn,←mul_assoc,←mul_assoc,
    ←mul_assoc,sign_pair,one_mul,←Finset.mul_prod_erase _ _ (mem_range.mpr hn)]
  exact mul_neg_of_pos_of_neg (by positivity)
    (mul_neg_of_neg_of_pos (sub_neg.mpr h₁) hp)

theorem falling (hn : 1≤n) (hx : 0<x) (h : x<y) (hy : clear n y) :
    (threshold n).eval y<(threshold n).eval x := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope _ _ h (threshold n).continuousOn
    (fun z _ => (threshold n).hasDerivAt z)
  have ht := turn hn (hx.trans hc.1) (le_trans hc.2.le hy)
  rw [he,div_lt_iff₀ (sub_pos.mpr h),zero_mul,sub_neg] at ht
  exact ht

theorem field_spectrum (hn : 1≤n) (hr : 0<r) (h : clear n r) :
    ∃ f, Split (derivative (field n r)) (n-1) f ∧
      ∀ i, i<n-1 → node n r 1<f i := by
  have hs (i : ℕ) (hi : i<n-1) :=
    field_stationary hr (Nat.succ_pos i) (show i+1<n by omega)
  choose! f h₁ h₂ using hs
  refine ⟨f,⟨(natDegree_derivative_le _).trans (Nat.sub_le_sub_right
    (field_width n r) 1),?_,h₂⟩,?_⟩
  · intro i j hij hj
    exact (h₁ i (hij.trans hj)).2.trans
      ((spaced h hr (Nat.succ_lt_succ hij) (by omega)).trans_lt (h₁ j hj).1)
  intro i hi
  apply lt_of_le_of_lt _ (h₁ i hi).1
  cases i with
  | zero => exact le_rfl
  | succ j => exact (node_inc hr (by omega) (by omega)).le

theorem field_left (hn : 1≤n) (hr : 0<r) :
    sign (n-1)*(derivative (field n r)).coeff (n-1)<0 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.add_sub_cancel,coeff_derivative,field_top (Nat.succ_pos _),sign_next,←mul_assoc,
      ←mul_assoc,←mul_assoc,mul_neg,sign_pair]
    have h₁ : 0<4^(n+1)/(2:ℝ) := by positivity
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) h₁) (by positivity)) (by positivity)

theorem cap_shape (hn : 1≤n) (hr : 0<r) (h : clear n r) :
    (∀ x, x≤node n r 1 → (derivative (field n r)).eval x<0) ∧
    (∀ x y, x≤y → y≤node n r 1 →
      (derivative (field n r)).eval x≤(derivative (field n r)).eval y) ∧
    (2≤n → ∀ x y, x<y → y≤node n r 1 →
      (derivative (field n r)).eval x<(derivative (field n r)).eval y) := by
  obtain ⟨f,hf,hu⟩ := field_spectrum hn hr h
  have hc := field_left hn hr
  exact ⟨fun _ hx => negative_left hf hc fun i hi => hx.trans_lt (hu _ hi),
    fun _ _ hx hy => rising_left hf hc (fun i hi => hy.trans_lt (hu _ hi)) hx,
    fun h₂ _ _ hx hy => rising_strict hf hc (by omega) (fun i hi => hy.trans_lt (hu _ hi)) hx⟩

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.turn
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.falling
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.field_spectrum
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.field_left
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.cap_shape
