import FiniteWidthSeparated
import FiniteWidthFactor

/-! The interior derivative vanishes at alternating extrema. This provides exact real-root locations for the motion with respect to the scaled width. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

theorem target_range (hr : 0<r) (hx : x∈Icc (0:ℝ) (1/r)) (n : ℕ) :
    |(target n r).eval x|≤1 :=
  target_bound n ⟨mul_nonneg hr.le hx.1,by rw [mul_comm];exact (le_div_iff₀ hr).mp hx.2⟩

theorem inner_node (hr : 0<r) (hi : 0< i) (hj : i<n) :
    node n r i∈Ioo 0 (1/r) :=
  ⟨(node_zero n r).symm.trans_lt (node_inc hr hi hj.le),
    (node_inc hr hj le_rfl).trans_eq (node_last (by omega) _)⟩

theorem target_still (hr : 0<r) (hi : 0< i) (hj : i<n) :
    (derivative (target n r)).eval (node n r i)=0 := by
  have h₀ := inner_node hr hi hj
  have h₁ := hit (n:=n) (by omega) hr i
  rw [←Polynomial.deriv]
  rcases sign_cases i with he|he
  · have hm : IsMaxOn (fun x => (target n r).eval x) (Icc (0:ℝ) (1/r)) (node n r i) := by
      intro x hx
      change (target n r).eval x≤(target n r).eval (node n r i)
      rw [h₁,he]
      exact (abs_le.mp (target_range hr hx n)).2
    exact (hm.isLocalMax (Icc_mem_nhds h₀.1 h₀.2)).deriv_eq_zero
  have hm : IsMinOn (fun x => (target n r).eval x) (Icc (0:ℝ) (1/r)) (node n r i) := by
    intro x hx
    change (target n r).eval (node n r i)≤(target n r).eval x
    rw [h₁,he]
    exact (abs_le.mp (target_range hr hx n)).1
  exact (hm.isLocalMin (Icc_mem_nhds h₀.1 h₀.2)).deriv_eq_zero

theorem rolle_window (h : (jump p).eval x=0) :
    ∃ z∈Ioo x (x+1), (derivative p).eval z=0 := by
  rw [value_jump,sub_eq_zero] at h
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_zero (show x<x+1 by linarith) p.continuousOn h.symm
  exact ⟨z,hz,by rw [←Polynomial.deriv];exact he⟩

theorem field_stationary (hr : 0<r) (hi : 0< i) (hj : i<n) :
    ∃ z∈Ioo (node n r i) (node n r i+1), (derivative (field n r)).eval z=0 := by
  apply rolle_window
  rw [field_equation,target_still hr hi hj]

theorem motion_stationary (hr : 0<r) (hi : i<n) :
    ∃ z∈Ioo (node n r i) (node n r i+1), (derivative (motion n r)).eval z=0 := by
  apply rolle_window
  rw [motion_jump,eval_mul,eval_X]
  cases i with
  | zero => rw [node_zero,zero_mul]
  | succ j => rw [target_still hr (by omega) hi,mul_zero]

theorem motion_real (hr : 0<r) (hc : clear n r) :
    ∃ f, Split (derivative (motion n r)) n f ∧
      ∀ i, i<n → f i∈Ioo (node n r i) (node n r i+1) := by
  choose! f h₁ h₂ using fun i (hi : i<n) => motion_stationary hr hi
  refine ⟨f,⟨(natDegree_derivative_le _).trans (Nat.sub_le_iff_le_add.mpr (motion_width ..)),
    ?_,h₂⟩,h₁⟩
  intro i j hi hj
  exact (h₁ i (hi.trans hj)).2.trans ((spaced hc hr hi hj.le).trans_lt (h₁ j hj).1)

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.target_range
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.inner_node
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.target_still
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.rolle_window
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.field_stationary
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.motion_stationary
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.motion_real
