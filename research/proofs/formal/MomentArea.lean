import MomentNext

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

open intervalIntegral

def mean (S : Train a) := powers S.points 1 / S.points.length
def orientation (S T : Train a) (N : ℕ) := (-1:ℝ)^N*lastGap N S T

theorem at_lower (A : Train a) (hx : x≤a.lo) (hn : 0<n) :
    testSum A.points (hinge x n)=0 := by
  rw [show testSum A.points (hinge x n)=testSum A.points (fun _ => 0) from
    congrArg List.sum (List.map_congr_left (fun p hp => hinge_right (hx.trans (A.valid p hp).1) hn))]
  rw [test_constant,mul_zero]

theorem trunc_zero (S T : Train a) (hx : x≤a.lo) (hn : 0<n) :
    truncated S T n x=0 := by rw [truncated,at_lower _ hx hn,at_lower _ hx hn,sub_zero]

theorem at_upper (A : Train a) (hx : a.hi≤x) (n : ℕ) :
    testSum A.points (hinge x n)=negatives (relocated A.points x) n := by
  rw [same_polynomial,mixedPower]
  apply congrArg List.sum
  exact List.map_congr_left fun p hp => by rw [hinge_left ((A.valid p hp).2.trans hx),pow_zero,one_mul]

theorem at_one (S : Train a) (x : ℝ) :
    negatives (relocated S.points x) 1=S.points.length*x-powers S.points 1 := by
  rw [same_polynomial,mixedPower,←test_constant]
  simp only [pow_zero,one_mul,pow_one,powers,sub_eq_add_neg]
  rw [test_add]
  simp [testSum]
  generalize S.points=xs
  induction xs <;> simp_all [add_comm]

theorem trunc_full (hp : Pair N S T) (hx : a.hi≤x) :
    truncated S T N x=orientation S T N := by
  rw [truncated,at_upper _ hx,at_upper _ hx,shifted_sign hp,orientation]

theorem trunc_first (hn : 2≤N) (hp : Pair N S T) (hx : a.hi≤x) :
    truncated S T (N+1) x=((N:ℝ)+1)*(x-mean S)*orientation S T N := by
  have hN : (N:ℝ) ≠ 0 := by positivity
  have he := beyond (xs:=relocated S.points x) (ys:=relocated T.points x)
    hn (by simp [relocated,hp.left]) (by simp [relocated,hp.right]) (shifted_match hp x)
  rw [at_one,shifted_sign hp,hp.left] at he
  rw [truncated,at_upper _ hx,at_upper _ hx,mean,hp.left,orientation]
  field_simp
  linarith only [he]

theorem total_area (hn : 2≤N) (hp : Pair N S T) :
    (∫ s in a.lo..a.hi, truncated S T N s)=(a.hi-mean S)*orientation S T N := by
  have he := integrated S T a.lo a.hi (N:=N+1) (by omega)
  rw [Nat.add_sub_cancel,trunc_first hn hp le_rfl,trunc_zero _ _ le_rfl (by omega),
    sub_zero,Nat.cast_succ,mul_assoc] at he
  exact mul_left_cancel₀ (by positivity : (N:ℝ)+1≠0) he

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.at_lower
#print axioms Kasumi.Buried.Moment.trunc_zero
#print axioms Kasumi.Buried.Moment.at_upper
#print axioms Kasumi.Buried.Moment.at_one
#print axioms Kasumi.Buried.Moment.trunc_full
#print axioms Kasumi.Buried.Moment.trunc_first
#print axioms Kasumi.Buried.Moment.total_area
