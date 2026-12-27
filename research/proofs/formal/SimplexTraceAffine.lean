import SimplexCompressed

/-! The affine interpolant of the inward trace is known from the pure
vertex controls. Bounding the residual on sorted rows gives two parallel
affine envelopes for the entire trace, including unsampled sign changes. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {d p : ℕ}

def cornerIn (h : Row d p → ℤ) (f : Side (Fin d)) := -h (fun _ => f)
def affineDefect (h : Row d p → ℤ) (w : Row d p) :=
  -(p : ℤ) * h w - ∑ j, cornerIn h (w j)
def affineFace (v : Side (Fin d) → ℤ) (x : Pt (Fin d)) := ∑ f, bary f x * v f
def translate (h : Row d p → ℤ) (r : ℤ) (f : Side (Fin d)) := (p : ℤ) * cornerIn h f + r

theorem affine_position (x : Pt (Fin d)) (v : Side (Fin d) → ℤ) (i : Fin p) :
    ∑ w : Row d p, traceWeight w x * (v (w i) : ℝ) = affineFace v x := by
  let factors (j : Fin p) (f : Side (Fin d)) := bary f x * if j = i then (v f : ℝ) else 1
  have h (j : Fin p) : (∑ f, factors j f) = if j = i then affineFace v x else 1 := by
    by_cases e : j = i
    · simp [e,factors,affineFace]
    · simp only [if_neg e,factors,mul_one,bary_sum]
  have he := Fintype.prod_sum factors
  simp only [h,prod_ite_eq' _ i (fun _ => affineFace v x),mem_univ,if_true] at he
  rw [he]
  exact sum_congr rfl fun w _ => by
    simp only [factors,prod_mul_distrib,prod_ite_eq' _ i (fun j => (v (w j) : ℝ)),mem_univ,
      if_true,traceWeight]

theorem affine_residual (h : Row d p → ℤ) (x : Pt (Fin d)) :
    traceBlend (affineDefect h) x =
      -(p : ℝ) * traceBlend h x - p * affineFace (cornerIn h) x := by
  have he : (∑ w : Row d p, traceWeight w x * ∑ j, (cornerIn h (w j) : ℝ)) =
      p * affineFace (cornerIn h) x := by
    simp only [mul_sum]
    rw [sum_comm]
    simp only [affine_position,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← he]
  simp only [traceBlend,affineDefect,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_natCast,
    Int.cast_sum,mul_sub,sum_sub_distrib,mul_left_comm _ (-(p : ℝ)),← mul_sum]

theorem defect_symmetric {h : Row d p → ℤ} (hh : RowSymmetric h) :
    RowSymmetric (affineDefect h) := by
  intro v w hm
  rw [affineDefect,affineDefect,hh _ _ hm]
  obtain ⟨σ,_,rfl⟩ := mem_image.mp hm
  rw [show (∑ j, cornerIn h (rearrange w σ j)) = ∑ j, cornerIn h (w j)
    from Equiv.sum_comp σ (fun j => cornerIn h (w j))]

theorem active_sorted {w : Row d p} {f : Side (Fin d)} (h : ∀ j, w j ≠ f) :
    sortedWord w ∈ faceRows f p := by
  rw [mem_face_rows,← count_zero,ordered_count (sorted_spec w).1,count_zero]
  exact ⟨(sorted_spec w).2,h⟩

theorem trace_interval {h : Row d p → ℤ} (hh : RowSymmetric h) {f : Side (Fin d)}
    {a b : ℤ} (hb : ∀ w ∈ faceRows f p, a ≤ h w ∧ h w ≤ b)
    {x : Pt (Fin d)} (hx : Inside x) (hf : OnFace f x) :
    (a : ℝ) ≤ traceBlend h x ∧ traceBlend h x ≤ b := by
  have h₁ (w : Row d p) : traceWeight w x * a ≤ traceWeight w x * (h w : ℝ) ∧
      traceWeight w x * (h w : ℝ) ≤ traceWeight w x * b := by
    by_cases hw : ∀ j, w j ≠ f
    · have he := hb _ (active_sorted hw)
      rw [hh _ _ (sorted_spec w).1] at he
      exact ⟨mul_le_mul_of_nonneg_left (by exact_mod_cast he.1) (trace_nonnegative hx w),
        mul_le_mul_of_nonneg_left (by exact_mod_cast he.2) (trace_nonnegative hx w)⟩
    push_neg at hw
    obtain ⟨j,hj⟩ := hw
    have hz : traceWeight w x = 0 :=
      prod_eq_zero (mem_univ j) (hj ▸ face_iff.mp hf)
    simp [hz]
  constructor
  · simpa only [← sum_mul,trace_unity,one_mul,traceBlend] using
      sum_le_sum (s := univ) (fun w _ => (h₁ w).1)
  · simpa only [← sum_mul,trace_unity,one_mul,traceBlend] using
      sum_le_sum (s := univ) (fun w _ => (h₁ w).2)

theorem affine_translate (h : Row d p → ℤ) (r : ℤ) (x : Pt (Fin d)) :
    affineFace (translate h r) x = p * affineFace (cornerIn h) x + r := by
  simp only [affineFace,translate,Int.cast_add,Int.cast_mul,Int.cast_natCast,mul_add,
    sum_add_distrib,mul_left_comm _ (p:ℝ),← sum_mul,← mul_sum,bary_sum,one_mul]

theorem affine_envelope {h : Row d p → ℤ} (hh : RowSymmetric h) {f : Side (Fin d)}
    {a b : ℤ} (hb : ∀ w ∈ faceRows f p, a ≤ affineDefect h w ∧ affineDefect h w ≤ b)
    {x : Pt (Fin d)} (hx : Inside x) (hf : OnFace f x) :
    affineFace (translate h a) x ≤ -(p : ℝ)*traceBlend h x ∧
    -(p : ℝ)*traceBlend h x ≤ affineFace (translate h b) x := by
  have he := trace_interval (defect_symmetric hh) hb hx hf
  rw [affine_residual] at he
  rw [affine_translate,affine_translate]
  constructor <;> linarith

end Kasumi.Simplex

#print axioms Kasumi.Simplex.affine_position
#print axioms Kasumi.Simplex.affine_residual
#print axioms Kasumi.Simplex.defect_symmetric
#print axioms Kasumi.Simplex.active_sorted
#print axioms Kasumi.Simplex.trace_interval
#print axioms Kasumi.Simplex.affine_translate
#print axioms Kasumi.Simplex.affine_envelope
