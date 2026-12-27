import SparseCount

/-! Interior support at a constrained optimum, with no rank assumption on the chosen powers. -/
noncomputable section
namespace Kasumi.Buried.Moment.Sparse
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

variable {F G H J : ℝ → ℝ} {U : Finset ℝ} {R₀ R₁ : Finset ℕ} {c b₀ : ℕ → ℝ}

variable {I : Finset ℕ} {v : ℝ}

variable {r : Coords N}

variable {o : ℝ}

theorem strict_freq (o : ℝ) (i : ℕ) (a : Range) (r : Coords N) :
    HasStrictFDerivAt (freq o i ∘ keep a r)
      (Stationary.differential a signs r (slope o i)) r := by
  apply strict_sum
  intro j
  simpa only [slope,Function.comp_def,id_eq,Nat.cast_succ,Nat.add_sub_cancel,mul_one] using
    ((hasStrictDerivAt_pow (i+1) (r j-o)).comp (r j) ((hasStrictDerivAt_id (r j)).sub_const o))

def stationary (o : ℝ) (a : Range) (r : Coords N) (I : Finset ℕ) :=
  IsLocalExtrOn (weighted signs invPressure ∘ keep a r)
    {y | ∀ i : ↥I, (freq o i.val ∘ keep a r) y=(freq o i.val ∘ keep a r) r} r

theorem components {w : ↥I → ℝ}
    (he : (∑ i : ↥I, w i • Stationary.differential a signs r (slope o i.val))+
      v • Stationary.differential a signs r derivativeInv=0)
    (j : Bool × Fin N) (hj : r j∈Ioo a.lo a.hi) :
    (∑ i : ↥I, w i*slope o i.val (r j))+v*derivativeInv (r j)=0 := by
  have hm := congrArg (fun f : Coords N →L[ℝ] ℝ => f (Pi.single j 1)) he
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.zero_apply,component a signs r _ j hj,
    smul_eq_mul] at hm
  apply mul_left_cancel₀ (all_signs j)
  rw [mul_zero,mul_add,Finset.mul_sum,mul_left_comm (signs j) v]
  refine Eq.trans ?_ hm
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem support (ho : o≤a.lo) (hx : ∀ j, Admits a (r j))
    (hs : row r true=S.points) (ht : row r false=T.points)
    (h : stationary o a r I) : small I.card S T := by
  classical
  obtain ⟨w,v,hnz,he⟩ := h.exists_multipliers_of_hasStrictFDerivAt
    (fun i : ↥I => strict_freq o i.val a r) (objective_strict a signs r hx)
  let V := Finset.univ.filter (fun i => r i ∈ Ioo a.lo a.hi)
  refine ⟨V.image r,sparse_bound ho w hnz ?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(Finset.mem_filter.mp hi).2,components he i (Finset.mem_filter.mp hi).2⟩
  intro p hp hh
  rw [←hs,←ht,joint_mem] at hp
  obtain ⟨i,rfl⟩ := hp
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hh⟩,rfl⟩

end Kasumi.Buried.Moment.Sparse
#print axioms Kasumi.Buried.Moment.Sparse.strict_freq
#print axioms Kasumi.Buried.Moment.Sparse.components
#print axioms Kasumi.Buried.Moment.Sparse.support
