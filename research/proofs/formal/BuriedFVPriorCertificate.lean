import BuriedFVPrior

/-! No extra gauge is needed for prior bounds. A shared semidiscrete enclosure cancels from total error. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

variable (b : ℝ → ℝ) (y : ℝ) (T : Train a)

structure PriorRadius (a : Range) (H : List ℝ) (N : ℕ) (eE : ℝ)
    (q r : Components) : Prop where
  work : |q.compression-r.compression| ≤ N*radEnds a workHeat H.sum
  shock : |q.shock-r.shock| ≤ N*radEnds a shockHeat H.sum
  friction : q.friction=r.friction
  space : |q.space-r.space| ≤ N*radEnds a actual H.sum+eE
  time : |q.time-r.time| ≤ eE
  iterate : q.iterate=r.iterate
  combined : |(q.space+q.time)-(r.space+r.time)| ≤ N*radEnds a actual H.sum
  closure : closeSum q=closeSum r

variable (w : Schedule a H)
include w
theorem prior_certificate (n : ℕ) :
    PriorRadius a H T.points.length (T.points.length*spreadE n a H)
      (exactTerms D α L hL b y T H) (prior n a T.points.length H) := by
  obtain ⟨hg,hs,hw⟩ := physical_prior D α L hL b y T (allowed_time w)
  have he : |T.points.length*(changeExact a H.sum-center n a H)| ≤
      T.points.length*spreadE n a H := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (center_bound w n) (Nat.cast_nonneg _)
  refine ⟨hw,hs,drag_sum D b y α T _ (allowed_time w),?_,?_,rfl,?_,?_⟩
  · simp only [exactTerms,prior,trainSpace]
    rw [mul_sub,sub_sub_sub_comm,←mul_sub]
    exact (abs_sub _ _).trans (by rw [add_comm]; exact add_le_add hg he)
  · simp only [exactTerms,prior,timeError]
    rw [←mul_sub,sub_sub_sub_cancel_left,←neg_sub, mul_neg,abs_neg]
    exact he
  · simp only [exactTerms,prior,timeError,trainSpace]
    convert hg using 1
    rw [←abs_neg]
    congr 1
    ring
  rw [exact_closure D α L hL b y T w,exact_prior_closure]

theorem total_prior :
    |trainError T H - T.points.length*(changeU a predictor H - avgEnds a actual H.sum)| ≤
      T.points.length*radEnds a actual H.sum := by
  rw [trainError,mul_sub,sub_sub_sub_cancel_left,abs_sub_comm]
  rw [gross_as_sum]
  exact sum_prior T (fun _ h => (prior_bounds h (allowed_time w).1).1)

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.prior_certificate
#print axioms Kasumi.BuriedFV.total_prior
