import RawRankCoefficients
import RawRankSlide

/-! The coefficient recursion is exactly multiplication by a linear factor, including factors at the origin. -/
namespace Kasumi.RawRank
variable {s t x y z q : ℝ} {A B : List ℝ} {n k : ℕ}

theorem slide_down (q : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    slide q (f n) (down n f)=down n (fun i => f (i+1)-q*f i) ++ [f 0] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [descend,slide,ih,descend];rfl

theorem down_last (n : ℕ) (f : ℕ → ℝ) :
    down (n+1) f=down n (fun i => f (i+1)) ++ [f 0] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [descend,ih,descend n]; rfl

theorem factor (q : ℝ) (A : List ℝ) :
    sequence (q::A)=bump q (sequence A) := by
  rw [sequence,sequence,List.length_cons,descend,descend A.length (coeff A),bump,slide_down,
    down_last A.length,add_root,high,zero,zero]
  simp only [add_root,zero_sub,neg_mul]

theorem zero_step (x : ℝ) (A : List ℝ) : slide 0 x A=x::A := by
  induction A generalizing x with
  | nil => rfl
  | cons y A ih => simp [slide,ih]

theorem strip_zero (A : List ℝ) :
    changes 0 (sequence (0::A))=changes 0 (sequence A) := by
  rw [factor,sequence,descend,bump,zero_step,neg_zero,zero_mul,skip]

theorem add_positive (hq : 0<q) (A : List ℝ) :
    changes 0 (sequence A)+1≤changes 0 (sequence (q::A)) := by
  rw [factor]
  exact gain hq (seq_nonzero _)

end Kasumi.RawRank
#print axioms Kasumi.RawRank.slide_down
#print axioms Kasumi.RawRank.down_last
#print axioms Kasumi.RawRank.factor
#print axioms Kasumi.RawRank.zero_step
#print axioms Kasumi.RawRank.strip_zero
#print axioms Kasumi.RawRank.add_positive
