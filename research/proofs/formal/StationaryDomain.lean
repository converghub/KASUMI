import BuriedThreshold

noncomputable section
namespace Kasumi.Buried.Stationary

open Set Finset

variable {J : Type*} [Fintype J]

def weighted (w : J → ℝ) (f : ℝ → ℝ) (x : J → ℝ) := ∑ j, w j*f (x j)
def constraint (w : J → ℝ) {K : ℕ} (k : Fin K) :=
  weighted w (fun p => p^(k.val+1))
def feasible (a : Range) (w : J → ℝ) (K : ℕ) :=
  {x : J → ℝ | (∀ j, Admits a (x j)) ∧ ∀ k : Fin K, constraint w k x = 0}

variable (a : Range) (w : J → ℝ) (K : ℕ)

theorem compact_domain : IsCompact (feasible a w K) := by
  let F := fun (k : Fin K) => {x | constraint w k x = 0}
  have hf : feasible a w K =
      (Set.univ.pi fun _ : J => Icc a.lo a.hi) ∩ ⋂ k, F k := by
    ext x
    simp only [feasible,Admits,F,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_pi,
      Set.mem_univ,forall_true_left,Set.mem_iInter]
  rw [hf]
  apply (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
  apply isClosed_iInter
  intro i
  apply isClosed_eq _ continuous_const
  unfold constraint weighted
  exact continuous_finset_sum _ (fun j _ =>
    continuous_const.mul ((continuous_apply j).pow _))

theorem continuous_objective :
    ContinuousOn (weighted w invPressure) (feasible a w K) := by
  unfold weighted
  refine continuousOn_finset_sum _ fun j _ => continuousOn_const.mul ?_
  apply ContinuousOn.div continuousOn_const
    ((continuous_apply j).continuousOn.add continuousOn_const)
  intro x hx
  have hp := positive (hx.1 j)
  change x j + 3 ≠ 0
  linarith

theorem exists_maximum (h : (feasible a w K).Nonempty) :
    ∃ x ∈ feasible a w K, IsMaxOn (weighted w invPressure) (feasible a w K) x :=
  (compact_domain a w K).exists_isMaxOn h (continuous_objective a w K)

end Kasumi.Buried.Stationary
#print axioms Kasumi.Buried.Stationary.compact_domain
#print axioms Kasumi.Buried.Stationary.continuous_objective
#print axioms Kasumi.Buried.Stationary.exists_maximum
