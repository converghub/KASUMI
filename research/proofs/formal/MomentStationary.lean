import MomentCount
import MomentEqual

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

open Stationary

variable {r : ℕ} {u : Coords N}
def small (K : ℕ) (S T : Train a) : Prop :=
   ∃ U : Finset ℝ, U.card≤K ∧ ∀ p ∈ S.points ++ T.points,
      p ∈ Ioo a.lo a.hi → p ∈ U

theorem component_eq (x : Coords N) {c : Fin K → ℝ} {v : ℝ}
    (he : (∑ k : Fin K, c k • differential a signs x (derivativePower k)) +
      v • differential a signs x (fun p => -D 1 p) = 0)
    (i : Bool × Fin N) (hi : x i ∈ Ioo a.lo a.hi) :
    (∑ k : Fin K, c k*derivativePower k (x i)) + v*(-D 1 (x i)) = 0 := by
  have hm := congrArg (fun h : (Coords N) →L[ℝ] ℝ => h (Pi.single i 1)) he
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.zero_apply,component a signs x _ i hi,
    smul_eq_mul] at hm
  apply mul_left_cancel₀ (all_signs i)
  rw [mul_zero,mul_add,Finset.mul_sum,mul_left_comm (signs i) v]
  refine Eq.trans ?_ hm
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

def Station (a : Range) (x : Coords N) (K : ℕ) (D : Jet) :=
  IsLocalExtrOn (weighted signs (D 0) ∘ keep a x)
    {y | ∀ k : Fin K, (constraint signs k ∘ keep a x) y =
      (constraint signs k ∘ keep a x) x} x

theorem strict_zero (hN : 2≤N) (hd : Chain a N D) (x : ℝ) (hx : Admits a x) :
    HasStrictDerivAt (D 0) (-D 1 x) x := by
  simpa using hd 0 (by omega) x hx

theorem size (hN : 2≤N) (hK : K=N-1+r) (hd : Chain a N D) (hc : Cap a D N r)
    (x : Coords N) (hx : ∀ j, Admits a (x j))
    (hs : row x true = S.points) (ht : row x false = T.points) (h : Station a x K D) :
    small K S T := by
  classical
  have hu := strict_sum a signs x (D 0) (fun p => -D 1 p)
    (fun j => strict_zero hN hd _ (hx j))
  obtain ⟨c,v,hcv,he⟩ := h.exists_multipliers_of_hasStrictFDerivAt (constraint_strict a signs x) hu
  let R := Finset.univ.filter (fun i => x i ∈ Ioo a.lo a.hi)
  refine ⟨R.image x,count_eq hd hc hN hK c v hcv _ ?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(Finset.mem_filter.mp hi).2,component_eq x he i (Finset.mem_filter.mp hi).2⟩
  intro p hp hh
  rw [←hs,←ht,joint_mem] at hp
  obtain ⟨i,rfl⟩ := hp
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hh⟩,rfl⟩

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.component_eq
#print axioms Kasumi.Buried.Moment.strict_zero
#print axioms Kasumi.Buried.Moment.size
