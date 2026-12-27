import BuriedFVTrain
import BuriedHistory

/-! A single coarse volume has N times the row heating. Higher moment twins agree on all three errors. -/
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

def trainError (T : Train a) (H : List ℝ) :=
  T.points.length*changeU a predictor H - gross T H.sum

theorem train_budget (ht : t ∈ Icc 0 (window a)) :
    gross T t = readWork D b y α L hL T t + readShock D b y α L hL T t +
      readDrag D b y α T t := by
  rw [work_sum _ _ _ _ _ _ _ _ ht,shock_sum _ _ _ _ _ _ _ _ ht,
    drag_sum _ _ _ _ _ _ ht,gross_form]
  ring

theorem train_ledger (w : Schedule a H) :
    T.points.length*changeU a predictor H - readWork D b y α L hL T H.sum =
      readShock D b y α L hL T H.sum + readDrag D b y α T H.sum +
      trainSpace T H + T.points.length*timeError a H + T.points.length*iterError a H := by
  unfold trainSpace timeError iterError
  rw [train_budget D α L hL b y T (allowed_time w)]
  ring

theorem train_spaces (H : List ℝ) :
    trainSpace T H = testSum T.points (fun p => spaceError a p H) := by
  have he : (fun p => spaceError a p H) =
      fun p => changeExact a H.sum+(-(4*H.sum))*(p+3) := by
    funext p
    unfold spaceError actual
    ring
  rw [he,test_add,test_constant,test_scale,trainSpace,gross]
  ring

theorem train_errors (H : List ℝ) :
    trainError T H = testSum T.points (fun p => totalError a p H) := by
  have he : (fun p => totalError a p H) =
      fun p => changeU a predictor H+(-(4*H.sum))*(p+3) := by
    funext p
    unfold totalError actual
    ring
  rw [he,test_add,test_constant,test_scale,trainError,gross]
  ring

theorem train_balance {Q : Row} (w : Schedule a H)
    (hp : Path D L hL m H (row a D α (seed a) (spread a)) Q) :
    volumeOf T*(heatContent L hL (Q B)-heatContent L hL (start a D B α)) =
      T.points.length*changeU a m H := by
  rw [←(path_gain D B α L hL (accepts m w) hp).thermal,increment,volumeOf]
  ring

variable {x : ℝ} {n : ℕ} (k : Fits a d n x) (hn : 1 ≤ n)
include hn
theorem twin_gross (t : ℝ) :
    gross (train k false) t = gross (train k true) t := by
  rw [gross_form,gross_form,affine_equal k 1 (-1) hn,twin_lengths k]

theorem twin_ledger (w : Schedule a H) :
    history D b y α L hL (train k false) n = history D b y α L hL (train k true) n ∧
    trainSpace (train k false) H = trainSpace (train k true) H ∧
    trainError (train k false) H = trainError (train k true) H ∧
    readShock D b y α L hL (train k false) H.sum - readShock D b y α L hL (train k true) H.sum =
      64*H.sum*separated d n x ∧
    readWork D b y α L hL (train k false) H.sum - readWork D b y α L hL (train k true) H.sum =
      -(64*H.sum*separated d n x) := by
  exact ⟨same_history D b y α L hL k hn,
    by rw [trainSpace,trainSpace,twin_lengths k,twin_gross k hn],
    by rw [trainError,trainError,twin_lengths k,twin_gross k hn],
    shock_gap D b y α L hL _ k (allowed_time w) hn,
    work_gap D b y α L hL _ k (allowed_time w) hn⟩

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.train_budget
#print axioms Kasumi.BuriedFV.train_ledger
#print axioms Kasumi.BuriedFV.train_spaces
#print axioms Kasumi.BuriedFV.train_errors
#print axioms Kasumi.BuriedFV.train_balance
#print axioms Kasumi.BuriedFV.twin_gross
#print axioms Kasumi.BuriedFV.twin_ledger
