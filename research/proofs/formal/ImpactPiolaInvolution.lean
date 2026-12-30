import ImpactPiolaSource

/-! The spatial flux is skew. Its contraction with a Hessian vanishes
before any regularity is required of the physical field. The time
derivative of the distributional constraint therefore agrees with the
spatial divergence of the evolution source. -/
noncomputable section
namespace Kasumi.Impact.Piola
open Coupled Wedge Film MeasureTheory Finset

variable {ψ : Scalar} {z : X}

theorem skew_sum (T : Axis → Axis → ℝ) (h : ∀ i j, T i j = -T j i) :
    (∑ i, ∑ j, T i j) = 0 := by
  have he : (∑ i, ∑ j, T i j) = -(∑ i, ∑ j, T i j) := by
    conv_lhs => rw [sum_comm]
    rw [←sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [←sum_neg_distrib]
    exact sum_congr rfl fun i _ => h i j
  linarith only [he]

theorem test_skew (B : Body) (A : Axis) (hp : ContDiffAt ℝ 2 ψ z) :
    (∑ i : Axis, work (dx i.succ ψ) (evolution B i A) z) =
      work (dx 0 ψ) (column B A) z := by
  have hs : (∑ i : Axis, ∑ j : Axis, evolution B i A j.succ z *
      dx j.succ (dx i.succ ψ) z) = 0 := by
    refine skew_sum _ fun i j => ?_
    rw [evolution_skew B z i j,Chart.mixed hp j.succ i.succ,neg_mul]
  have he (i : Axis) : work (dx i.succ ψ) (evolution B i A) z =
      B.ρ z * B.F z i A * dx i.succ (dx 0 ψ) z +
      ∑ j : Axis, evolution B i A j.succ z * dx j.succ (dx i.succ ψ) z := by
    rw [work,Fin.sum_univ_succ,evolution_time,Chart.mixed hp 0 i.succ]
  simp only [he,sum_add_distrib,hs,add_zero]
  symm
  rw [work,Fin.sum_univ_succ,column_time,zero_mul,zero_add]
  rfl

theorem test_derivative (hp : ContDiff ℝ 2 ψ) (k : Slot) : ContDiff ℝ 1 (dx k ψ) :=
  (hp.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

theorem derivative_supported (hp : ContDiff ℝ 2 ψ) (hs : w.Supported ψ) (k : Slot) :
    w.Supported (dx k ψ) := by
  intro p hn
  have hd := along (hp.differentiable (by norm_num) p) k
  have hk (j : Slot) : 0 ≤ basis k j := by
    simp only [basis,Pi.single_apply]
    split <;> simp
  by_cases h : w.start < p 0 ∧ w.left < p 1 ∧ 0 < p 2 ∧ 0 < p 3
  · have e (t : ℝ) (ht : t ∈ Set.Ici (0:ℝ)) : ψ (ray k p t) = 0 := by
      have hm (j : Slot) : p j ≤ ray k p t j :=
        le_add_of_nonneg_right (mul_nonneg ht (hk j))
      apply hs
      rintro ⟨_,u,_,v,_,x,_,y⟩
      exact hn ⟨h.1,(hm 0).trans_lt u,h.2.1,(hm 1).trans_lt v,h.2.2.1,
        (hm 2).trans_lt x,h.2.2.2,(hm 3).trans_lt y⟩
    exact (uniqueDiffOn_Ici _ _ Set.left_mem_Ici).eq_deriv _ hd.hasDerivWithinAt
      ((hasDerivAt_const _ (0:ℝ)).hasDerivWithinAt.congr_of_mem e Set.left_mem_Ici)
  have e (t : ℝ) (ht : t ∈ Set.Iic (0:ℝ)) : ψ (ray k p t) = 0 := by
    have hm (j : Slot) : ray k p t j ≤ p j :=
      add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg ht (hk j))
    apply hs
    rintro ⟨u,_,v,_,x,_,y,_⟩
    exact h ⟨u.trans_le (hm 0),v.trans_le (hm 1),x.trans_le (hm 2),y.trans_le (hm 3)⟩
  exact (uniqueDiffOn_Iic _ _ Set.right_mem_Iic).eq_deriv _ hd.hasDerivWithinAt
    ((hasDerivAt_const _ (0:ℝ)).hasDerivWithinAt.congr_of_mem e Set.right_mem_Iic)

theorem extension_skew (A : Axis) (z : X) (hp : ContDiffAt ℝ 2 ψ z) :
    (∑ j : Axis, work (dx j.succ ψ) (solidEvolution d w b i j A) z) =
      work (dx 0 ψ) (solidColumn d w b i A) z := by
  by_cases hs : S.material z = .solid
  · simpa only [solidEvolution,solidColumn,zeroExtend,if_pos hs,work] using
      test_skew (Solution.field d w b i z) A hp
  simp [solidEvolution,solidColumn,zeroExtend,hs,work]

variable (h : S.Oriented) (hp : ContDiff ℝ 2 ψ)
include h hp

theorem weak_involution (A : Axis) :
    (∑ j : Axis, ∫ z in w.box, work (dx j.succ ψ) (solidEvolution d w b i j A) z) =
      ∫ z in w.box, work (dx 0 ψ) (solidColumn d w b i A) z := by
  have hi (j : Axis) := (field_evolution d w b i h (test_derivative hp j.succ) j A).integrable
  rw [←integral_finset_sum _ (fun j _ => hi j)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z =>
    extension_skew d w b i A z hp.contDiffAt)

theorem wall_advection (hs : w.Supported ψ) :
    wallTest w (dx 0 ψ) + (∑ j : Axis, wallMotion d w b j (dx j.succ ψ)) = 0 := by
  have he := weak_involution d w b false h hp 0
  have hv (j : Axis) := (evolution_source d w b false h (test_derivative hp j.succ)
    (derivative_supported w hp hs j.succ) j 0).identity
  have hc := (constraint_source d w b false h (test_derivative hp 0)
    (derivative_supported w hp hs 0) 0).identity
  unfold work at he
  simp only [hv,hc,charge_values.1,←sum_mul] at he
  apply mul_right_cancel₀ S.solid.density.ne'
  rw [add_mul,he,zero_mul,add_neg_cancel]

end Kasumi.Impact.Piola
#print axioms Kasumi.Impact.Piola.skew_sum
#print axioms Kasumi.Impact.Piola.test_skew
#print axioms Kasumi.Impact.Piola.test_derivative
#print axioms Kasumi.Impact.Piola.derivative_supported
#print axioms Kasumi.Impact.Piola.extension_skew
#print axioms Kasumi.Impact.Piola.weak_involution
#print axioms Kasumi.Impact.Piola.wall_advection
