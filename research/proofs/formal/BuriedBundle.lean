import BuriedPole
import BuriedBudget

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

structure Train (a : Range) where
  points : List ℝ
  valid : ∀ x ∈ points, Admits a x

def measured (T : Train a) (F : ∀ p, Admits a p → ℝ) := (T.points.pmap F T.valid).sum

theorem transform (T : Train a) (F : ∀ p, Admits a p → ℝ) (f : ℝ → ℝ)
    (he : ∀ p (h : Admits a p), F p h = f p) :
    measured T F = testSum T.points f := by
  unfold measured testSum
  apply congrArg List.sum
  rw [←List.pmap_eq_map T.valid]
  exact List.pmap_congr_left _ fun p _ h _ => he p h

structure Fits (a : Range) (d : ℝ) (n : ℕ) (x : ℝ) : Prop where
  lo : a.lo ≤ x
  pos : 0 < d
  hi : x+(n+1:ℝ)*d ≤ a.hi

variable (k : Fits a d n x)

include k in
theorem allowed (e : Bool) : ∀ p ∈ tiles d n e x, Admits a p := by
  intro z hz
  obtain ⟨he,hl⟩ := support d n x k.pos.le e hz
  exact ⟨k.lo.trans he,hl.trans k.hi⟩

def train (e : Bool) : Train a := ⟨tiles d n e x,allowed k e⟩

theorem indistinguishable (F : ∀ p, Admits a p → ℝ) (f : ℝ → ℝ)
    (he : ∀ p (h : Admits a p), F p h = f p) (hf : Low d n f) :
    measured (train k false) F = measured (train k true) F := by
  rw [transform _ F f he,transform _ F f he]
  exact discard d n f x hf

theorem test_constant (T : List ℝ) (c : ℝ) :
    testSum T (fun _ => c) = T.length*c := by
  induction T with
  | nil => simp [testSum]
  | cons t T ih =>
    simp only [testSum,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one] at ih ⊢
    rw [ih]
    ring

theorem test_add (T : List ℝ) (f g : ℝ → ℝ) :
    testSum T (fun p => f p+g p) = testSum T f + testSum T g :=
  List.sum_map_add

theorem test_scale (T : List ℝ) (f : ℝ → ℝ) (c : ℝ) :
    testSum T (fun p => c*f p) = c*testSum T f := List.sum_map_mul_left _ _ _

end Kasumi.Buried
#print axioms Kasumi.Buried.transform
#print axioms Kasumi.Buried.allowed
#print axioms Kasumi.Buried.indistinguishable
#print axioms Kasumi.Buried.test_constant
#print axioms Kasumi.Buried.test_add
#print axioms Kasumi.Buried.test_scale
