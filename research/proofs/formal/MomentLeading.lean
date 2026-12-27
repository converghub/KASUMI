import MomentInterpolate
import MomentSamples

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

theorem extend_eq (h : Smooth a N D) (hk : k<N) (hx : Admits a x) :
    extend a D N k x=D k x := continue_eq h _ _ (by omega) hx

theorem leading (h : Smooth a (N+1) D) (hn : 2≤N)
    (p : ℝ[X]) (U : Finset ℝ) (hp : p.natDegree<N) (hu : U.card=N)
    (hz : ∀ z∈U, Admits a z ∧ D 1 z=p.eval z) :
    ∃ z, Admits a z ∧ p.coeff (N-1)=-((-1:ℝ)^N)*N*D N z := by
  let b : Range := ⟨(1+a.lo)/2,a.hi+1,by linarith only [a.strong],
    by linarith only [a.strong,a.valid]⟩
  have hb : ∀ z∈U, z ∈ Ioo b.lo b.hi ∧ extend a D (N+1) 1 z=p.eval z := by
    intro z hU
    obtain ⟨h₁,h₂⟩ := hz z hU
    refine ⟨?_,(extend_eq h (by omega) h₁).trans h₂⟩
    unfold b
    exact ⟨by simp only;linarith only [a.strong,h₁.1],by simp only;linarith only [h₁.2]⟩
  obtain ⟨z,_,he⟩ := between_nodes (N:=N) (fun _ hi x _ => global h hi x)
    (N-1) 1 (by omega) p U (by omega) (by omega) hb
  refine ⟨atEdge a z,on_edge a z,?_⟩
  simp only [Nat.factorial_one,Nat.cast_one,one_mul,extend,Nat.add_sub_cancel,Nat.sub_self,
    continued] at he
  have hf : N.factorial = N*(N-1).factorial := by
    simpa only [Nat.sub_add_cancel (by omega : 1≤N)] using Nat.factorial_succ (N-1)
  rw [hf,Nat.cast_mul] at he
  have hr : (-1:ℝ)^N=(-1:ℝ)^(N-1)*(-1) := by
    rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  rw [hr]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N-1)) : ((N-1).factorial:ℝ) ≠ 0)
  linarith only [he]

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.extend_eq
#print axioms Kasumi.Buried.Moment.leading
