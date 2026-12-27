import SimplexLinearTest

/-! P2 vertex and edge slots. A zero second coefficient pads each edge
slot. No orientation or enumeration of the edges is required. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Slot (I : Type) := Side I ⊕ (Side I × Side I)

def shapeFn : Slot I → Scalar I
  | .inl f => vertexShape f
  | .inr (f,g) => edgeShape f g

def exponents : Slot I → Fin 2 → BPower I
  | .inl f => ![raiseExp (raiseExp 0 f) f,raiseExp 0 f]
  | .inr (f,g) => ![raiseExp (raiseExp 0 f) g,0]

def signs : Slot I → Fin 2 → ℤ
  | .inl _ => ![2,-1]
  | .inr _ => ![4,0]

def slotMon (p : Slot I) (j : Fin 2) := baryMon (exponents p j)

theorem slot_degree (p : Slot I) (j : Fin 2) : total (exponents p j) ≤ 2 := by
  rcases p with f | ⟨f,g⟩ <;> fin_cases j <;>
    simp [exponents,raiseExp_total,show total (0 : BPower I) = 0 by simp [total]]

theorem poly_slotMon (p : Slot I) (j : Fin 2) : Poly 2 (slotMon p j) :=
  poly_mono (poly_baryMon _) (slot_degree p j)

theorem poly_shapeFn (p : Slot I) : Poly 2 (shapeFn p) := by
  rcases p with f | ⟨f,g⟩
  · exact poly_vertex _
  · exact poly_edge _ _

omit [DecidableEq I] in
theorem bary_zero (x : Pt I) : baryMon 0 x = 1 := by simp [baryMon]

theorem shape_decompose (p : Slot I) : shapeFn p = combine (slotMon p) (fun j => (signs p j : ℝ)) := by
  funext x
  rcases p with f | ⟨f,g⟩ <;>
    simp [shapeFn,combine,slotMon,signs,exponents,Fin.sum_univ_two,bary_raised,bary_zero,
      vertexShape,edgeShape]
  ring

def slotUnits (f : Side I) (p q : Slot I) : ℤ :=
  ∑ i, signs p i * ∑ j, signs q j * derivativeUnits f (exponents p i) (exponents q j)

def forceTensor (f : Side I) (p q : Slot I) : ℤ :=
  (Nat.factorial (Fintype.card I - 1) : ℤ) * (slotUnits f q p - slotUnits f p q)

def tensorDen (d : ℕ) : ℕ := 2 * Nat.factorial (d+4)

theorem slot_integral {n : ℕ} (V : Volume I n) (hn : 4 ≤ n)
    (f : Side I) (p q : Slot I) :
    fact (Fintype.card I+4) * rayIntegral V f (shapeFn p) (shapeFn q) =
      (slotUnits f p q : ℝ) := by
  rw [shape_decompose p,shape_decompose q,ray_combination V f _ (poly_slotMon q)]
  simp only [slotUnits,Int.cast_sum,Int.cast_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_left_comm (fact _) (↑(signs p i) : ℝ),mul_left_comm (fact _) (↑(signs q j) : ℝ)]
  unfold slotMon
  rw [derivative_formula V hn _ _ _ (slot_degree p i) (slot_degree q j)]

theorem tensor_skew (f : Side I) (p q : Slot I) :
    forceTensor f p q = -forceTensor f q p := by
  unfold forceTensor
  ring

theorem tensor_zero (f : Side I) (p : Slot I) : forceTensor f p p = 0 := by simp [forceTensor]

theorem tensor_local {n : ℕ} (V : Volume I n) (hn : 4 ≤ n)
    (f : Side I) (p q : Slot I) :
    (forceTensor f p q : ℝ) / tensorDen (Fintype.card I) =
      fact (Fintype.card I-1) *
        (rayIntegral V f (shapeFn q) (shapeFn p) - rayIntegral V f (shapeFn p) (shapeFn q)) / 2 := by
  rw [forceTensor,Int.cast_mul,Int.cast_natCast,Int.cast_sub,
    ← slot_integral V hn,← slot_integral V hn]
  have he : (tensorDen (Fintype.card I) : ℝ) = 2 * fact (Fintype.card I+4) := by
    simp [tensorDen,fact]
  rw [he]
  change fact _ * _ / _ = _
  field_simp [fact_nonzero]
  ring

end Kasumi.Simplex

#print axioms Kasumi.Simplex.slot_degree
#print axioms Kasumi.Simplex.poly_slotMon
#print axioms Kasumi.Simplex.poly_shapeFn
#print axioms Kasumi.Simplex.bary_zero
#print axioms Kasumi.Simplex.shape_decompose
#print axioms Kasumi.Simplex.slot_integral
#print axioms Kasumi.Simplex.tensor_skew
#print axioms Kasumi.Simplex.tensor_zero
#print axioms Kasumi.Simplex.tensor_local
