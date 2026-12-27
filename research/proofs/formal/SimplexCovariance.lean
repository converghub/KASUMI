import SimplexVelocity

/-! The simplex tensor is a covariance matrix with a missing state of
value zero. Its induced infinity norm on the closed simplex is at most
one half. The bound is attained in every dimension above one. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {x z : Pt I} {M : ℝ}

omit [DecidableEq I] in
theorem covariance_form (x z : Pt I) :
    let μ := ∑ j, x j * z j
    ∑ i, z i * H x z i = (∑ i, x i * (z i-μ)^2) + slack x * μ^2 := by
  let μ := ∑ j, x j * z j
  have h (i : I) : x i * (z i-μ)^2 =
      z i * H x z i - (x i * z i)*μ + x i * μ^2 := by unfold H μ; ring
  change _ = (∑ i, x i * (z i-μ)^2) + slack x * μ^2
  simp only [h,sum_add_distrib,sum_sub_distrib,← sum_mul,slack,μ]
  ring

omit [DecidableEq I] in
theorem covariance_positive (hx : Inside x) (z : Pt I) : 0 ≤ ∑ i, z i * H x z i := by
  rw [covariance_form]
  exact add_nonneg (sum_nonneg fun i _ => mul_nonneg (hx.1 i) (sq_nonneg _))
    (mul_nonneg hx.2 (sq_nonneg _))

omit [DecidableEq I] in
theorem coord_upper (hx : Inside x) (i : I) : x i ≤ 1 :=
  (single_le_sum (f := x) (fun j _ => hx.1 j) (mem_univ i)).trans (sub_nonneg.mp hx.2)

theorem H_bound (hx : Inside x) (hz : ∀ i, |z i| ≤ M) (i : I) : |H x z i| ≤ M / 2 := by
  let s := univ.erase i
  have hM := le_trans (abs_nonneg _) (hz i)
  have hs : ∑ j ∈ s, x j ≤ 1-x i := by
    have he : x i + ∑ j ∈ s, x j = ∑ j, x j := add_sum_erase univ x (mem_univ i)
    linarith [show ∑ j, x j ≤ 1 from sub_nonneg.mp hx.2]
  have he : |∑ j ∈ s, x j * z j| ≤ (1-x i)*M := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right hs hM)
    rw [sum_mul]
    exact sum_le_sum fun j _ => by rw [abs_mul,abs_of_nonneg (hx.1 j)]
                                   exact mul_le_mul_of_nonneg_left (hz j) (hx.1 j)
  have hi : |(1-x i)*z i| ≤ (1-x i)*M := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (coord_upper hx i))]
    exact mul_le_mul_of_nonneg_left (hz i) (sub_nonneg.mpr (coord_upper hx i))
  have hd : z i - ∑ j, x j * z j = (1-x i)*z i - ∑ j ∈ s, x j * z j := by
    rw [← add_sum_erase univ _ (mem_univ i)]
    unfold s
    ring
  rw [H,hd,abs_mul,abs_of_nonneg (hx.1 i)]
  refine (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add hi he)) (hx.1 i)).trans ?_
  nlinarith [mul_nonneg (sq_nonneg (x i-1/2)) hM]

theorem H_bound_attained (i j : I) (hij : i ≠ j) :
    ∃ x z : Pt I, Inside x ∧ (∀ k, |z k| ≤ 1) ∧ H x z i = 1/2 := by
  let x : Pt I := fun k => (if k = i then 1/2 else 0) + (if k = j then 1/2 else 0)
  let z : Pt I := fun k => if k = i then 1 else -1
  have hs : ∑ k, x k = 1 := by simp [x,sum_add_distrib]; norm_num
  have hv : ∑ k, x k * z k = 0 := by
    simp only [x,add_mul,sum_add_distrib,ite_mul,zero_mul]
    simp [z,Ne.symm hij]
  refine ⟨x,z,⟨fun k => ?_,?_⟩,fun k => ?_,?_⟩
  · unfold x; split <;> split <;> norm_num
  · rw [slack,hs,sub_self]
  · unfold z; split <;> norm_num
  · rw [H,hv]; simp [z,x,hij]

omit [DecidableEq I] in
theorem mon_unit (hx : Inside x) (a : Power I) : |mon a x| ≤ 1 := by
  rw [mon,abs_prod]
  refine prod_le_one (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow,abs_of_nonneg (hx.1 i)]
  exact pow_le_one₀ (hx.1 i) (coord_upper hx i)

theorem ray_unit (hx : Inside x) (f : Side I) (i : I) : |ray f i x| ≤ 1 := by
  rw [ray,knot,abs_le]
  split <;> constructor <;> linarith [hx.1 i,coord_upper hx i]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.covariance_form
#print axioms Kasumi.Simplex.covariance_positive
#print axioms Kasumi.Simplex.coord_upper
#print axioms Kasumi.Simplex.H_bound
#print axioms Kasumi.Simplex.H_bound_attained
#print axioms Kasumi.Simplex.mon_unit
#print axioms Kasumi.Simplex.ray_unit
