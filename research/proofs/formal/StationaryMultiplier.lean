import StationaryTangent
import StationaryPolynomial

/-! For K matching moments, a constrained optimum with nonzero signed weights uses at most K distinct pressures in the open interval. This also covers dependent constraint gradients. -/
noncomputable section
namespace Kasumi.Buried.Stationary

open Filter Set Topology
variable {J : Type*} [Fintype J] (a : Range) (w x : J → ℝ)

variable {K : ℕ}

def derivativePower (k : Fin K) (p : ℝ) := ((k.val:ℝ)+1)*p^k.val
def derivativeInv (p : ℝ) := -((p+3)^2)⁻¹

theorem objective_strict (hx : ∀ i, Admits a (x i)) :
    HasStrictFDerivAt (weighted w invPressure ∘ keep a x)
      (differential a w x derivativeInv) x := by
  apply strict_sum
  intro j
  have ht := (hasStrictDerivAt_id (x j)).add_const (3:ℝ)
  have hn : id (x j) + 3 ≠ 0 := by simp only [id_eq]; linarith only [positive (hx j)]
  have hh := (hasStrictDerivAt_inv hn).comp (x j) ht
  change HasStrictDerivAt (fun p : ℝ => 1/(p+3)) _ (x j)
  simpa [Function.comp_def,derivativeInv,one_div] using hh

theorem constraint_strict (k : Fin K) :
    HasStrictFDerivAt (constraint w k ∘ keep a x)
      (differential a w x (derivativePower k)) x := by
  apply strict_sum
  intro j
  simpa [derivativePower] using hasStrictDerivAt_pow (k.val+1) (x j)

theorem multipliers (hx : x ∈ feasible a w K)
    (hmax : IsMaxOn (weighted w invPressure) (feasible a w K) x) :
    ∃ (c : Fin K → ℝ) (v : ℝ), (c,v) ≠ 0 ∧
      (∑ k : Fin K, c k • differential a w x (derivativePower k)) +
        v • differential a w x derivativeInv = 0 :=
  (local_constrained a w x hx hmax).exists_multipliers_of_hasStrictFDerivAt
    (constraint_strict a w x) (objective_strict a w x hx.1)

theorem at_interior {c : Fin K → ℝ} {v : ℝ}
    (he : (∑ k : Fin K, c k • differential a w x (derivativePower k)) +
      v • differential a w x derivativeInv = 0)
    (i : J) (hi : x i ∈ Ioo a.lo a.hi) (hw : w i ≠ 0) :
    (∑ k : Fin K, c k*derivativePower k (x i)) + v*derivativeInv (x i) = 0 := by
  classical
  have hm := congrArg (fun u : (J → ℝ) →L[ℝ] ℝ => u (Pi.single i 1)) he
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.zero_apply,component a w x _ i hi,
    smul_eq_mul] at hm
  apply mul_left_cancel₀ hw
  rw [mul_zero,mul_add,Finset.mul_sum,mul_left_comm (w i) v]
  refine Eq.trans ?_ hm
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem interior_bound (hK : 0 < K) (hw : ∀ i, w i ≠ 0)
    (hx : x ∈ feasible a w K) (hmax : IsMaxOn (weighted w invPressure) (feasible a w K) x) :
    ∃ U : Finset ℝ, U.card ≤ K ∧ ∀ i, x i ∈ Ioo a.lo a.hi → x i ∈ U := by
  classical
  obtain ⟨c,v,hcv,he⟩ := multipliers a w x hx hmax
  let J' := Finset.univ.filter (fun i => x i ∈ Ioo a.lo a.hi)
  refine ⟨J'.image x,pressure_count c v _ hK hcv ?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨by linarith only [positive (hx.1 i)],
      at_interior a w x he i (Finset.mem_filter.mp hi).2 (hw i)⟩
  intro i hi
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩,rfl⟩

end Kasumi.Buried.Stationary
#print axioms Kasumi.Buried.Stationary.objective_strict
#print axioms Kasumi.Buried.Stationary.constraint_strict
#print axioms Kasumi.Buried.Stationary.multipliers
#print axioms Kasumi.Buried.Stationary.at_interior
#print axioms Kasumi.Buried.Stationary.interior_bound
