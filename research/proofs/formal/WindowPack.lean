import WindowEncode

/-! Keep one outer box. Remove trivial and reversed exclusions.
Nontrivial exclusions remain open, so contact points must survive. -/
namespace Kasumi.Window
open RawRank Buried Buried.Hermite PressureScan Condition Fiber
variable {U V : List ℝ} {B : List Span} {l u : ℚ}
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y : ℝ}
variable {m n : ℕ} {I : Span}

def box (I : Span) (r : Rule) : Span :=
  match r with
  | .fail => (1,0)
  | .test (.low l) => (max I.1 l,I.2)
  | .test (.high u) => (I.1,min I.2 u)
  | _ => I

def addHole : Rule → List Span
  | .omitOpen l u => if l<u then [(l,u)] else []
  | _ => []

def avoids (x : ℝ) (z : Span) := x≤(z.1:ℝ) ∨ (z.2:ℝ)≤x

theorem pack_one (I : Span) (r : Rule) (x : ℝ) :
    x∈interval (box I r) ∧ (∀ z∈addHole r, avoids x z) ↔
      x∈interval I ∧ Obeys r x := by
  cases r with
  | fail => simp [box,Fiber.interval,Obeys,Set.mem_Icc]
  | test e =>
    cases e <;> simp [box,Fiber.interval,Set.mem_Icc,addHole,Obeys,FreeAt,
      Rat.cast_max,Rat.cast_min,max_le_iff,le_min_iff] <;> tauto
  | omitOpen a b =>
    by_cases h : a<b
    · simp [box,addHole,h,avoids,Obeys]
    have he : (b:ℝ)≤(a:ℝ) := by exact_mod_cast not_lt.mp h
    have hx := (le_total x (a:ℝ)).imp_right (he.trans ·)
    simp [box,addHole,h,Obeys,hx]

def trim (I : Span) (rs : List Rule) := rs.foldl box I
def holes (rs : List Rule) := rs.flatMap addHole

theorem box_holes (I : Span) (rs : List Rule) (x : ℝ) :
    x∈interval (trim I rs) ∧ (∀ z∈holes rs, avoids x z) ↔
      x∈interval I ∧ ∀ r∈rs, Obeys r x := by
  induction rs generalizing I with
  | nil => simp [trim,holes]
  | cons r rs ih =>
    rw [show trim I (r::rs)=trim (box I r) rs by rfl,
      show holes (r::rs)=addHole r++holes rs by rfl,List.forall_mem_append,List.forall_mem_cons]
    have hp := pack_one I r x
    have hs := ih (box I r)
    tauto

theorem proper {z : Span} {rs : List Rule} (h : z∈holes rs) :
    z.1<z.2 ∧ Rule.omitOpen z.1 z.2∈rs := by
  obtain ⟨r,hr,hh⟩ := List.mem_flatMap.mp h
  cases r with
  | fail | test _ => simp [addHole] at hh
  | omitOpen a b =>
    by_cases he : a<b
    · simp [addHole,he] at hh
      subst z
      exact ⟨he,hr⟩
    simp [addHole,he] at hh

end Kasumi.Window
#print axioms Kasumi.Window.pack_one
#print axioms Kasumi.Window.box_holes
#print axioms Kasumi.Window.proper
