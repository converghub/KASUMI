import BalancedSecond

/-! The area of the integrated CDF gap is exactly half the last difference times the excess of the pooled variance. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

open intervalIntegral

def totalSquare (S T : Train a) := powers S.points 2+powers T.points 2
def variance (S T : Train a) :=
  totalSquare S T/(2*S.points.length) - (mean S)^2

theorem trunc_second (hn : 2≤N) (hp : Pair N S T) (hx : a.hi≤x) :
    4*N*truncated S T (N+2) x =
      ((N:ℝ)+2)*(2*(N*x-powers S.points 1)^2+2*N*x^2-4*x*powers S.points 1+
        totalSquare S T)*orientation S T N := by
  have he := second_identity (xs:=relocated S.points x) (ys:=relocated T.points x) hn
    (by simp [relocated,hp.left]) (by simp [relocated,hp.right]) (shifted_match hp x)
  rw [at_one,relocated_two,relocated_two,hp.left,hp.right,
    ←hp.matches' 1 (by omega),shifted_sign hp] at he
  rw [truncated,at_upper _ hx,at_upper _ hx,totalSquare,orientation]
  linarith only [he]

theorem square_area (hn : 2≤N) (hp : Pair N S T) :
    4*N*(∫ s in a.lo..a.hi, truncated S T (N+1) s) =
      (2*(N*a.hi-powers S.points 1)^2+2*N*a.hi^2-4*a.hi*powers S.points 1+
        totalSquare S T)*orientation S T N := by
  have he := integrated S T a.lo a.hi (N:=N+2) (by omega)
  rw [show N+2-1=N+1 by omega,trunc_zero _ _ le_rfl (by omega),sub_zero,
    Nat.cast_add,Nat.cast_ofNat] at he
  apply mul_left_cancel₀ (by positivity : (N:ℝ)+2≠0)
  linear_combination 4*N*he+trunc_second hn hp (x:=a.hi) le_rfl

theorem sum_same (hn : 2≤N) (hp : Pair N S T) (hq : Pair N A B)
    (hm : mean S=mean A) : powers S.points 1=powers A.points 1 := by
  rw [mean,mean,hp.left,hq.left] at hm
  exact (div_left_inj' (by positivity : (N:ℝ)≠0)).mp hm

theorem excess_exact (hn : 2≤N) (hp : Pair N S T) (hq : Pair N A B)
    (hd : orientation S T N=orientation A B N) (hm : mean S=mean A) :
    4*N*excess A B S T N=orientation S T N*(totalSquare S T-totalSquare A B) := by
  have he := square_area hn hq
  rw [←hd,←sum_same hn hp hq hm] at he
  rw [excess,integral_sub ((rho_cont S T _).intervalIntegrable _ _)
    ((rho_cont A B _).intervalIntegrable _ _)]
  linear_combination square_area hn hp-he

theorem variance_area (hn : 2≤N) (hp : Pair N S T) (hq : Pair N A B)
    (hd : orientation S T N=orientation A B N) (hm : mean S=mean A) :
    2*excess A B S T N=orientation S T N*(variance S T-variance A B) := by
  rw [variance,variance,hp.left,hq.left,hm]
  have hn' : (N:ℝ)≠0 := by positivity
  field_simp
  linarith only [excess_exact hn hp hq hd hm]

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.trunc_second
#print axioms Kasumi.Buried.Moment.Balanced.square_area
#print axioms Kasumi.Buried.Moment.Balanced.sum_same
#print axioms Kasumi.Buried.Moment.Balanced.excess_exact
#print axioms Kasumi.Buried.Moment.Balanced.variance_area
