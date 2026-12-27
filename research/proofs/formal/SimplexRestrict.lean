import SimplexSplitIntegral

/-! Exact subdivision of a Bernstein trace by integer matrix products.
For a cut in the ratio r:u the moved vertex has weight u/(r+u).
The child net includes its measure factor and has the additional
common denominator (r+u)^(p+1). -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {d p : ℕ}

def part (r u : ℤ) : ℝ := (r : ℝ) / (r + (u:ℝ))
def splitDen (p : ℕ) (r u : ℤ) : ℤ := (r+u)^(p+1)

def splitEntry (i j : Side (Fin d)) (r u : ℤ) (a b : Side (Fin d)) : ℤ :=
  (if a = b then r+u else 0) +
    if a = i then r * ((if b = j then 1 else 0) - (if b = i then 1 else 0)) else 0

def childNet (i j : Side (Fin d)) (r u : ℤ) (h : Row d p → ℤ) (w : Row d p) :=
  u * ∑ v, h v * ∏ k, splitEntry i j r u (w k) (v k)

theorem part_inside {r u : ℤ} (hr : 0 < r) (hu : 0 < u) :
    0 < part r u ∧ part r u < 1 := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  exact ⟨div_pos hr' (add_pos hr' hu'),(div_lt_one (add_pos hr' hu')).mpr
    (lt_add_of_pos_right _ hu')⟩

theorem part_complement {r u : ℤ} (hr : 0 < r) (hu : 0 < u) :
    1-part r u = part u r := by
  have ht : 0 < (r:ℝ)+u := by exact_mod_cast add_pos hr hu
  rw [part,part,add_comm (u:ℝ)]
  field_simp

theorem splitDen_positive (p : ℕ) {r u : ℤ} (hr : 0 < r) (hu : 0 < u) :
    0 < (splitDen p r u : ℝ) := by
  exact_mod_cast (pow_pos (add_pos hr hu) (p+1))

theorem split_entry (i j : Side (Fin d)) {r u : ℤ} (hr : 0 < r) (hu : 0 < u)
    (x : Pt (Fin d)) (b : Side (Fin d)) :
    ∑ a, bary a x * (splitEntry i j r u a b : ℝ) =
      ((r:ℝ)+u)*bary b (moveKnot i j (part r u) x) := by
  have ht : 0 < (r:ℝ)+u := by exact_mod_cast add_pos hr hu
  simp only [splitEntry,Int.cast_add,Int.cast_ite,Int.cast_zero,Int.cast_sub,Int.cast_mul,
    Int.cast_one,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,
    if_true,moved_bary,part]
  field_simp
  ring

theorem split_product (i j : Side (Fin d)) {r u : ℤ} (hr : 0 < r) (hu : 0 < u)
    (x : Pt (Fin d)) (v : Row d p) :
    (∑ w, traceWeight w x * ∏ k, (splitEntry i j r u (w k) (v k) : ℝ)) =
      ((r:ℝ)+u)^p * traceWeight v (moveKnot i j (part r u) x) := by
  have he := Fintype.prod_sum (fun k a => bary a x * (splitEntry i j r u a (v k) : ℝ))
  simp only [split_entry i j hr hu,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at he
  exact he.symm

theorem moved_trace (i j : Side (Fin d)) {r u : ℤ} (hr : 0 < r) (hu : 0 < u)
    (h : Row d p → ℤ) (x : Pt (Fin d)) :
    traceBlend (childNet i j r u h) x = (u:ℝ)*((r:ℝ)+u)^p *
      traceBlend h (moveKnot i j (part r u) x) := by
  simp only [traceBlend,childNet,Int.cast_mul,Int.cast_sum,Int.cast_prod,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  calc
    _ = (u:ℝ) * h v *
      ∑ w, traceWeight w x * ∏ k, (splitEntry i j r u (w k) (v k) : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [split_product i j hr hu]; ring

theorem child_identity (i j : Side (Fin d)) {r u : ℤ} (hr : 0 < r) (hu : 0 < u)
    (h : Row d p → ℤ) (x : Pt (Fin d)) :
    traceBlend (childNet i j r u h) x =
      (splitDen p r u : ℝ) * (1-part r u) * traceBlend h (moveKnot i j (part r u) x) := by
  rw [moved_trace i j hr hu,part_complement hr hu,show part u r = (u:ℝ)/(u+(r:ℝ)) from rfl,splitDen,Int.cast_pow,Int.cast_add,
    pow_succ,add_comm (u:ℝ)]
  have ht : 0 < (r:ℝ)+u := by exact_mod_cast add_pos hr hu
  field_simp
  ring

theorem child_symmetric (i j : Side (Fin d)) (r u : ℤ) {h : Row d p → ℤ} (hh : RowSymmetric h) :
    RowSymmetric (childNet i j r u h) := by
  intro v w hm
  obtain ⟨σ,_,rfl⟩ := mem_image.mp hm
  let e : Equiv.Perm (Row d p) := ⟨fun z => rearrange z σ,fun z => rearrange z σ⁻¹,
    fun _ => by simp only [rearrange_mul,mul_inv_cancel,rearrange_one],
    fun _ => by simp only [rearrange_mul,inv_mul_cancel,rearrange_one]⟩
  rw [childNet,childNet,← Equiv.sum_comp e]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  have hz : e z ∈ orbitWords z := mem_image.mpr ⟨σ,mem_univ _,rfl⟩
  rw [hh _ _ hz]
  exact congrArg (h z * ·) (Equiv.prod_comp σ (fun k => splitEntry i j r u (w k) (z k)))

end Kasumi.Simplex

#print axioms Kasumi.Simplex.part_inside
#print axioms Kasumi.Simplex.part_complement
#print axioms Kasumi.Simplex.splitDen_positive
#print axioms Kasumi.Simplex.split_entry
#print axioms Kasumi.Simplex.split_product
#print axioms Kasumi.Simplex.moved_trace
#print axioms Kasumi.Simplex.child_identity
#print axioms Kasumi.Simplex.child_symmetric
