import BalancedTangent

/-! Any interior extremum must use at most N+1 nodes when the energy derivative is positive at every common free critical point. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

variable {c : Option (Fin N) → ℝ}
variable (hi : Inside a r) (us : row r true=S.points) (ut : row r false=T.points)
include hi us ut

theorem independent (hn : 2≤N) (hp : Pair N S T)
    (hw : N+1<(allNodes S T).card)
    (he : (∑ i, c i • gradient a r i)=0) : c=0 := by
  have ha := congrArg (fun u : Coords N →L[ℝ] ℝ => u (fun _ => 1)) he
  simp only [Fintype.sum_option,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.zero_apply,
    normal hi,parallel hi us ut hp,mul_zero,Finset.sum_const_zero,add_zero,zero_add] at ha
  have hz : c none=0 := (mul_eq_zero.mp ha).resolve_right (by positivity)
  rw [Fintype.sum_option,hz,zero_smul,zero_add] at he
  let w : Fin N → ℝ := fun i => c (some i)
  have hw₀ : w=0 := by
    by_contra hw'
    have hne : (w,(0:ℝ))≠0 := fun h => hw' (congrArg Prod.fst h)
    have h₁ : (∑ i, w i • Stationary.differential a signs r (derivativePower i))+
        (0:ℝ) • Stationary.differential a signs r derivativeInv=0 := by
      rw [zero_smul,add_zero];exact he
    have hb : (allNodes S T).card≤N := by
      apply pressure_count w 0 _ (by omega) hne
      intro p hm
      rw [allNodes,List.mem_toFinset,←us,←ut,joint_mem] at hm
      obtain ⟨j,rfl⟩ := hm
      refine ⟨by linarith only [a.strong,(hi j).1],?_⟩
      exact at_interior a signs r h₁ j (hi j) (all_signs _)
    omega
  funext i
  cases i with
  | none => exact hz
  | some k => exact congrFun hw₀ k

def Optimize (a : Range) (r : Coords N) (F G : ℝ → ℝ) :=
  IsLocalExtrOn (combined F G ∘ keep a r)
    {y | ∀ i : Option (Fin N), (anchor i ∘ keep a r) y=(anchor i ∘ keep a r) r} r

theorem small_nodes (hn : 2≤N) (hp : Pair N S T) (hf : Regular F f) (hg : Regular G g)
    (hmin : Optimize a r F G)
    (hw : ∀ q, Free S q → Free T q → 0<force S q f+force T q g) :
    (allNodes S T).card≤N+1 := by
  by_contra! hh
  obtain ⟨q,hs,ht⟩ := common (by omega) hp hh
  obtain ⟨c,v,h₀,h₁⟩ := hmin.exists_multipliers_of_hasStrictFDerivAt
    (d_anchor a r) (d_combined a r hf hg)
  have he := congrArg (fun u : Coords N →L[ℝ] ℝ => u (displacement r q)) h₁
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.zero_apply,smul_eq_mul,
    silent hi us ut hp hs ht,mul_zero,Finset.sum_const_zero,zero_add,works hi us ut] at he
  have hv := (mul_eq_zero.mp he).resolve_right (hw q hs ht).ne'
  rw [hv,zero_smul,add_zero] at h₁
  exact h₀ (Prod.ext (independent hi us ut hn hp hh h₁) hv)

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.independent
#print axioms Kasumi.Buried.Moment.Balanced.small_nodes
