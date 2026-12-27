import BalancedCritical

noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

def force (S : Train a) (q : ℝ) (f : ℝ → ℝ) :=
  testSum S.points (fun p => f p/(p-q))

structure Free (S : Train a) (q : ℝ) : Prop where
  avoid : ∀ p∈S.points, p≠q
  cancel : force S q (fun _ => 1)=0

theorem logarithmic (xs : List ℝ) (hs : ∀ p∈xs, p≠q) :
    eval (loc q) (derivative (prodP xs))=eval (loc q) (prodP xs)*
      testSum xs (fun p => 1/(p-q)) := by
  induction xs with
  | nil => simp [prodP,testSum]
  | cons p xs ih =>
    have h := sub_ne_zero.mpr (hs p List.mem_cons_self)
    have he := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
    rw [prodP,derivative_mul,derivative_sub,derivative_X,derivative_C,
      eval_add,eval_mul,eval_mul,eval_mul,sub_zero,eval_sub,eval_X,eval_C,he]
    rw [show loc q-loc p=p-q by unfold loc;ring]
    simp only [sub_zero,eval_one,testSum,List.map_cons,List.sum_cons]
    field_simp
    ring

theorem free_of_critical (he : eval z (derivative (prodP S.points))=0)
    (hz : eval z (prodP S.points)≠0) : Free S (loc z) := by
  have hv (p : ℝ) (hp : p∈S.points) : p≠loc z := by
    intro ht
    exact hz ((prod_origin ..).mpr ⟨p,hp,ht ▸ revert_loc z⟩)
  have hl := logarithmic S.points hv
  rw [revert_loc,he] at hl
  exact ⟨hv,(mul_eq_zero.mp hl.symm).resolve_left hz⟩

theorem common (hn : 0<N) (hp : Pair N S T)
    (hw : N+1<(allNodes S T).card) : ∃ q, Free S q ∧ Free T q := by
  obtain ⟨z,hz,hs,ht⟩ := open_critical hn hp hw
  obtain ⟨_,he⟩ := constant_difference hp.left hp.right hp.matches'
  refine ⟨loc z,free_of_critical hz hs,free_of_critical ?_ ht⟩
  rw [←slopes he];exact hz

theorem force_next (hs : Free S q) (k : ℕ) :
    force S q (fun p => p^(k+1))=powers S.points k+q*force S q (fun p => p^k) := by
  unfold powers force
  rw [←test_scale,←test_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have he := sub_ne_zero.mpr (hs.avoid p hp)
  simp only [pow_succ]
  field_simp
  ring

theorem preserved (hp : Pair N S T) (hs : Free S q) (ht : Free T q) (hk : k≤N) :
    force S q (fun p => p^k)=force T q (fun p => p^k) := by
  induction k with
  | zero => simp only [pow_zero,hs.cancel,ht.cancel]
  | succ k ih =>
    rw [force_next hs,force_next ht,hp.matches' k (by omega),ih (by omega)]

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.logarithmic
#print axioms Kasumi.Buried.Moment.Balanced.free_of_critical
#print axioms Kasumi.Buried.Moment.Balanced.common
#print axioms Kasumi.Buried.Moment.Balanced.force_next
#print axioms Kasumi.Buried.Moment.Balanced.preserved
