import BuriedRecord

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {d x : ℝ} {n : ℕ}
variable (D : ℝ) (b : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
  (i : I) (T : Train a) (t : ℝ) (k : Fits a d n x)

variable (ht : t ∈ Icc 0 (window a))

theorem twin_lengths : (train k false).points.length = (train k true).points.length := by
  simp [train,count]

theorem affine_equal (A B : ℝ) (hn : 1 ≤ n) :
    testSum (train k false).points (fun z => A*z+B) =
      testSum (train k true).points (fun z => A*z+B) :=
  discard d n _ x (low_enlarge (low_affine d A B) hn)

theorem rates_rewritten :
    testSum T.points rate = testSum T.points (fun z => 1*z+(-5))+
      16*testSum T.points invPressure := by
  rw [←test_scale,←test_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  rw [rate_form (T.valid z hz),invPressure]
  ring

theorem rate_difference (hn : 1 ≤ n) :
    testSum (train k false).points rate-testSum (train k true).points rate =
      16*separated d n x := by
  rw [rates_rewritten,rates_rewritten,affine_equal k 1 (-5) hn,
    ←pole d n x k.pos (a.strong.trans_le k.lo)]
  unfold gap train
  ring

include ht
theorem shock_sum : readShock D b y α L hL T t = 4*t*testSum T.points rate := by
  rw [readShock,transform _ _ (fun z => 4*t*rate z),test_scale]
  intro z h
  rw [shock_total h ht]
  ring

theorem drag_sum : readDrag D b y α T t = T.points.length*(16*t) := by
  rw [readDrag,transform _ _ (fun _ => 16*t) (fun _ h => drag_total h ht D b y α),test_constant]

theorem work_sum :
    readWork D b y α L hL T t =
      4*t*(testSum T.points (fun z => 1*z+(-1))-testSum T.points rate) := by
  rw [readWork,transform _ _ (fun z => 4*t*((1*z+(-1))+(-1)*rate z)),
    test_scale,test_add,test_scale]
  · ring
  intro z h
  rw [rev_total h ht]
  ring

theorem shock_gap (hn : 1 ≤ n) :
    readShock D b y α L hL (train k false) t-readShock D b y α L hL (train k true) t =
      64*t*separated d n x := by
  rw [shock_sum _ _ _ _ _ _ _ _ ht,shock_sum _ _ _ _ _ _ _ _ ht,←mul_sub,rate_difference k hn]
  ring

theorem work_gap (hn : 1 ≤ n) :
    readWork D b y α L hL (train k false) t-readWork D b y α L hL (train k true) t =
      -(64*t*separated d n x) := by
  rw [work_sum _ _ _ _ _ _ _ _ ht,work_sum _ _ _ _ _ _ _ _ ht,affine_equal k 1 (-1) hn]
  linear_combination -4*t*rate_difference k hn

end Kasumi.Buried
#print axioms Kasumi.Buried.twin_lengths
#print axioms Kasumi.Buried.affine_equal
#print axioms Kasumi.Buried.rates_rewritten
#print axioms Kasumi.Buried.rate_difference
#print axioms Kasumi.Buried.shock_sum
#print axioms Kasumi.Buried.drag_sum
#print axioms Kasumi.Buried.work_sum
#print axioms Kasumi.Buried.shock_gap
#print axioms Kasumi.Buried.work_gap
