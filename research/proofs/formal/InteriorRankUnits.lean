import InteriorRankValue
import MedianLift

/-! The full history at order n determines the n normalized lower sums and their order-zero count. Equal normalized moments imply equal complete histories. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

open Buried.Moment.Higher Buried.Moment.Higher.Optic BuriedFV
variable {A : Buried.Range} {J : List ℝ} {T : Train A}
variable (D : ℝ) (b₀ : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

def unpack (n : ℕ) (U : List ℝ) : Fin n → ℝ :=
  fun i => if h : i.val<U.length then U[i.val] else 0

theorem unpack_exact (hl : U.length=n) : List.ofFn (unpack n U)=U := by
  have he : unpack n U=row U hl := by
    funext i
    rw [unpack,dif_pos (by omega)]
    rfl
  rw [he,row_exact]

theorem unpack_row (f : Fin n → ℝ) : unpack n (List.ofFn f)=f :=
  List.ofFn_injective (unpack_exact List.length_ofFn)

theorem normalized_covers : Lobe.measured d (List.ofFn f) (List.ofFn g) ↔ Covers d f g := by
  rw [Lobe.measured,List.forall₂_iff_get]
  constructor
  · rintro ⟨_,h⟩
    have hu (i : Fin n) := h i.val (by simp) (by simp)
    simp only [List.get_ofFn] at hu
    exact ⟨fun i => (hu i).1,fun i => (hu i).2.1,fun i => (hu i).2.2⟩
  intro h
  refine ⟨by simp,fun k hk _ => ?_⟩
  rw [List.get_ofFn,List.get_ofFn]
  let i : Fin n := ⟨k,by simpa using hk⟩
  exact ⟨h.1 i,h.2.1 i,h.2.2 i⟩

theorem decode_covers (hl : T.points.length=n) (h : Lobe.measured d (Lobe.units T) V) :
    Covers d (unpack n (Lobe.units T)) (unpack n V) := by
  have hp : (Lobe.units T).length=n := by simpa only [Lobe.units,List.length_map] using hl
  rw [←normalized_covers,unpack_exact hp,unpack_exact (h.length_eq.symm.trans hp)]
  exact h

theorem row_power (f : Fin n → ℝ) (i : Fin n) : powers (List.ofFn f) i.val=moments f i := by
  rw [powers,testSum,List.map_ofFn,List.sum_ofFn]
  rfl

def samples (Z : History A n) (i : Fin (n+1)) := Lobe.observations Z i.val

theorem decoded_sums (hl : T.points.length=n+1) :
    samples (history D b₀ y₀ α L hL T n)=moments (unpack (n+1) (Lobe.units T)) := by
  funext i
  have hp : (Lobe.units T).length=n+1 := by simpa only [Lobe.units,List.length_map] using hl
  rw [samples,Lobe.normalized D b₀ y₀ α L hL T (Nat.le_of_lt_succ i.isLt),
    ←row_power,unpack_exact hp]

def trainOf (A : Buried.Range) (hf : Boxed f) :=
  Median.embed A (List.ofFn f) (List.forall_mem_ofFn_iff.mpr hf)

theorem train_count (A : Buried.Range) (hf : Boxed f) : (trainOf A hf).points.length=n := by
  simp [trainOf,Median.embed]

theorem train_units (ha : A.lo<A.hi) (hf : Boxed f) : Lobe.units (trainOf A hf)=List.ofFn f :=
  Median.embedded ha _

def liftPoly (A : Buried.Range) := C A.lo+C (A.hi-A.lo)*X

theorem lift_degree (A : Buried.Range) (k : ℕ) : ((liftPoly A)^k).natDegree≤k := by
  have hp : (liftPoly A).natDegree≤1 := by
    refine (natDegree_add_le ..).trans (max_le ?_ ?_)
    · simp
    exact (natDegree_C_mul_le ..).trans_eq natDegree_X
  rw [natDegree_pow]
  exact (Nat.mul_le_mul_left k hp).trans_eq (Nat.mul_one _)

theorem lifted_sum (A : Buried.Range) (hf : Boxed f) (k : ℕ) :
    powers (trainOf A hf).points k=Lobe.lowerSum k ((liftPoly A)^k) (powers (List.ofFn f)) := by
  rw [Lobe.lowerSum,←Moment.eval_sum _ _ (lift_degree A k)]
  simp only [powers,trainOf,Median.embed,testSum,List.map_map,Function.comp_def,liftPoly,
    eval_pow,eval_add,eval_mul,eval_C,eval_X,Median.inflate]

theorem occurs {F G : Fin (n+1) → ℝ} (A : Buried.Range) (hf : Boxed F) (hg : Boxed G)
    (hm : moments F=moments G) : Matches n (trainOf A hf) (trainOf A hg) := by
  intro k hk
  rw [lifted_sum,lifted_sum,Lobe.lowerSum,Lobe.lowerSum]
  apply Finset.sum_congr rfl
  intro j hj
  have hu : j<n+1 := (Finset.mem_range.mp hj).trans_le (Nat.succ_le_succ hk)
  rw [show powers (List.ofFn F) j=moments F ⟨j,hu⟩ from row_power F ⟨j,hu⟩,
    show powers (List.ofFn G) j=moments G ⟨j,hu⟩ from row_power G ⟨j,hu⟩,hm]

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.unpack_exact
#print axioms Kasumi.InteriorRank.unpack_row
#print axioms Kasumi.InteriorRank.normalized_covers
#print axioms Kasumi.InteriorRank.decode_covers
#print axioms Kasumi.InteriorRank.row_power
#print axioms Kasumi.InteriorRank.decoded_sums
#print axioms Kasumi.InteriorRank.train_count
#print axioms Kasumi.InteriorRank.train_units
#print axioms Kasumi.InteriorRank.lift_degree
#print axioms Kasumi.InteriorRank.lifted_sum
#print axioms Kasumi.InteriorRank.occurs
