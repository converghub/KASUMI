import RawRankCoefficients

/-! The two variations of the polynomial and its reflection sum to at most its degree. -/
namespace Kasumi.RawRank
variable {s t x y z q : ℝ} {A B : List ℝ} {n k : ℕ}

theorem alternating (f : ℕ → ℝ) (n : ℕ) :
    down (n+1) (fun i => (-1:ℝ)^i*f i)=
    (stripe (down (n+1) f)).map (fun y => (-1:ℝ)^n*y) := by
  induction n with
  | zero => simp [down,stripe,flip,List.range_succ]
  | succ n ih =>
    rw [descend (n+1),ih,descend (n+1),stripe,List.map_cons]
    simp only [flip,List.map_map,Function.comp_def,pow_succ,mul_neg_one,neg_mul_neg]

theorem scale_signs (n : ℕ) (A : List ℝ) :
    changes 0 (A.map fun y => (-1:ℝ)^n*y)=changes 0 A := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : A.map (fun y => (-1:ℝ)^(n+1)*y)=flip (A.map fun y => (-1:ℝ)^n*y) := by
      simp [flip,List.map_map,Function.comp_def,pow_succ]
    rw [he,flip_change,neg_zero,ih]

theorem reflected (A : List ℝ) :
    changes 0 (sequence (flip A))=changes 0 (stripe (sequence A)) := by
  rw [sequence,show (flip A).length=A.length by simp [flip],
    show coeff (flip A)=(fun n => (-1:ℝ)^n*coeff A n) from funext (reflect A),
    alternating,scale_signs]
  rfl

theorem total (A : List ℝ) :
    changes 0 (sequence A)+changes 0 (sequence (flip A))≤A.length := by
  rw [reflected]
  have hn : sequence A≠[] := by
    intro h
    have ht := seq_size A
    rw [h,List.length_nil] at ht
    omega
  simpa only [seq_size,Nat.add_sub_cancel] using bounded hn

end Kasumi.RawRank
#print axioms Kasumi.RawRank.alternating
#print axioms Kasumi.RawRank.scale_signs
#print axioms Kasumi.RawRank.reflected
#print axioms Kasumi.RawRank.total
