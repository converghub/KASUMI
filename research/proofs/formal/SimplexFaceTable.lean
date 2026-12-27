import SimplexFacetUnits
import SimplexInteger

/-! Integration by contraction of an integer moment table with the
integer-scaled velocity nodes and the mixed area coefficients. The
general contraction accepts arbitrary ordering of the velocity slots. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]


variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}

def nodalInts (V : Vertices I ℤ) (E : Edges I ℤ) : Slot I → I → ℤ
  | .inl f => fun i => V i f
  | .inr (f,g) => fun i => E i f g

def integerTrace (a : α → Slot I) (V : α → I → ℤ) (i : I) (x : Pt I) :=
  ∑ k, (V k i : ℝ) * shapeFn (a k) x

def integerMoment (f : Side I) (r : BPower I) (a : α → Slot I)
    (V : α → I → ℤ) (i : I) :=
  ∑ k, V k i * velocityWeight f r (a k)

def integerTable (f : Side I) (r : β → BPower I) (B : β → I → ℤ)
    (a : α → Slot I) (V : α → I → ℤ) :=
  ∑ j, ∑ i, B j i * integerMoment f (r j) a V i

omit [DecidableEq I] in
theorem nodal_trace {v : Vertices I ℝ} {e : Edges I ℝ}
    {V : Vertices I ℤ} {E : Edges I ℤ} {t : ℝ}
    (hv : ∀ i f, (V i f : ℝ) = t*v i f) (he : ∀ i f g, (E i f g : ℝ) = t*e i f g)
    (i : I) (x : Pt I) :
    integerTrace id (nodalInts V E) i x = t * nodalField v e i x := by
  rw [integerTrace,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [id_eq,nodalInts,shapeFn,hv,he,nodalField,nodal,mul_add,mul_sum,mul_assoc]

variable [Nonempty I]

theorem integer_moment (R : Rule I n) (hn : Fintype.card I + 2 ≤ n)
    (f : Side I) (r : BPower I) (hr : total r ≤ Fintype.card I - 1)
    (a : α → Slot I) (V : α → I → ℤ) (i : I) :
    normalizedFace R f (fun x => baryMon r x * integerTrace a V i x) =
      (integerMoment f r a V i : ℝ) := by
  have h (x : Pt I) : baryMon r x * integerTrace a V i x =
      ∑ k, (V k i : ℝ) * (baryMon r x * shapeFn (a k) x) := by
    rw [integerTrace,mul_sum]
    exact sum_congr rfl fun k _ => mul_left_comm _ _ _
  simp only [h,normalized_sum R f (fun k x => (V k i : ℝ) * (baryMon r x * shapeFn (a k) x)),
    normalized_scale,slot_normalized R hn f r hr,integerMoment,Int.cast_sum,Int.cast_mul]

theorem integer_table (R : Rule I n) (hn : Fintype.card I + 2 ≤ n)
    (f : Side I) (r : β → BPower I) (hr : ∀ j, total (r j) ≤ Fintype.card I - 1)
    (B : β → I → ℤ) (a : α → Slot I) (V : α → I → ℤ)
    (v : Field I) (s o : ℝ)
    (h : ∀ x, s * normal v f x =
      o * ∑ j, baryMon (r j) x * ∑ i, (B j i : ℝ) * integerTrace a V i x) :
    fact (2*Fintype.card I) * s * rate R v f = o * (integerTable f r B a V : ℝ) := by
  have H : (fun x => s * normal v f x) =
      fun x => o * ∑ j, ∑ i, (B j i : ℝ) * (baryMon (r j) x * integerTrace a V i x) := by
    funext x
    rw [h]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [mul_comm _ s,mul_assoc,← normalized_rate,← normalized_scale,H,normalized_scale,
    normalized_sum R f (fun j x => ∑ i, (B j i : ℝ) * (baryMon (r j) x * integerTrace a V i x))]
  simp only [integerTable,Int.cast_sum,Int.cast_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [normalized_sum R f (fun i x => (B j i : ℝ) * (baryMon (r j) x * integerTrace a V i x))]
  simp only [normalized_scale,integer_moment R hn f (r j) (hr j)]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.nodal_trace
#print axioms Kasumi.Simplex.integer_moment
#print axioms Kasumi.Simplex.integer_table
