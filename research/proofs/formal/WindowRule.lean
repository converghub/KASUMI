import WindowEvent

/-! A Hall quota gives zero, one or two half-lines, a single excluded open
interval or an outright contradiction. The endpoints remain rational. -/
namespace Kasumi.Window
open RawRank Buried Buried.Hermite PressureScan Condition Fiber
variable {U V : List ℝ} {B : List Span} {l u : ℚ}
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y : ℝ}
variable {m n : ℕ} {I : Span}

inductive Rule where
  | fail
  | test (r : Event)
  | omitOpen (l u : ℚ)
  deriving DecidableEq, Repr

def Obeys (r : Rule) (x : ℝ) : Prop :=
  match r with
  | .fail => False
  | .test e => FreeAt e x
  | .omitOpen l u => x≤(l:ℝ) ∨ (u:ℝ)≤x

def either : Event → Event → Rule
  | .free,_ | _,.free => .test .free
  | .low a,.low b => .test (.low (min a b))
  | .high a,.high b => .test (.high (max a b))
  | .low a,.high b => .omitOpen b a
  | .high a,.low b => .omitOpen a b

theorem union_rule (e f : Event) (x : ℝ) :
    Obeys (either e f) x ↔ FreeAt e x ∨ FreeAt f x := by
  cases e <;> cases f <;>
    simp [either,FreeAt,Obeys,Rat.cast_min,Rat.cast_max,min_le_iff,le_max_iff,or_comm]

def pairRules (n m : ℕ) (e f : Event) : List Rule :=
  if m<n then [.fail] else
  if n=m then [.test e,.test f] else
  if n+1=m then [either e f] else []

theorem budget (e f : Event) (x : ℝ) (n m : ℕ) :
    (∀ r∈pairRules n m e f, Obeys r x) ↔ n+rise e x+rise f x ≤ m := by
  unfold pairRules
  split_ifs <;> (try simp [union_rule]) <;>
    by_cases he : FreeAt e x <;> by_cases hf : FreeAt f x <;>
    simp [Obeys,he,hf,rise] <;> try omega

def constrain (m k : ℕ) (v w : Profile) :=
  pairRules (k+v.always+w.always) m v.extra w.extra

theorem caps (ha : Pinned o A x) (k m : ℕ) (l u : ℚ) :
    let P := fixedPart o
    (∀ r∈constrain m k (profile P l false) (profile P u true), Obeys r x) ↔
      k+beyond A.points l u ≤ m := by
  simp only [constrain,budget,beyond,profile_exact ha]
  omega

theorem two_rules (m k : ℕ) (v w : Profile) :
    (constrain m k v w).length ≤ 2 := by
  unfold constrain pairRules
  split_ifs <;> simp

end Kasumi.Window
#print axioms Kasumi.Window.union_rule
#print axioms Kasumi.Window.budget
#print axioms Kasumi.Window.caps
#print axioms Kasumi.Window.two_rules
