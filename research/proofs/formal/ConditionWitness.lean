import ConditionSearch

/-! A checked rational trial may accelerate consistency decisions. The algebraic fallback remains mandatory when every trial fails. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : Data} {P : List Device} {f : Device}
variable {L : Cut.Line ℚ N} {M : System N} {S : List Band} {I : Cut.Box ℚ}

def valid (M : System N) (S : List Band) (I : Cut.Box ℚ) (r : ℚ) :=
  decide (I.1≤r ∧ r≤I.2 ∧ route M S r=.eq)

def selectPoint (M : System N) (S : List Band) (I : Cut.Box ℚ) (G : List ℚ) :=
  G.find? (valid M S I)

def locateAll (M : System N) (S : List Band) (I : Cut.Box ℚ) (k : ℕ)
    (G : List ℚ) : Finding :=
  match selectPoint M S I G with
  | some r => ⟨true,0,(r,r)⟩
  | none => walk M S (route M S) I k

theorem valid_at (hw : RightWay M S) (r : ℚ) :
    valid M S I r=true ↔ Legal M S I r := by
  simp only [valid,decide_eq_true_eq,equal_iff hw,Legal,Fiber.interval,Set.mem_Icc,
    Rat.cast_le,and_assoc]

theorem selected (hw : RightWay M S) (G : List ℚ) {r : ℚ}
    (he : selectPoint M S I G=some r) : Legal M S I r :=
  (valid_at hw r).mp (List.find?_some he)

theorem verdict (hw : RightWay M S) (I : Cut.Box ℚ) (k : ℕ) (G : List ℚ) :
    (locateAll M S I k G).yes=true ↔ Possible M S I := by
  rw [locateAll]
  split
  · rename_i r he
    exact iff_of_true rfl ⟨r,selected hw G he⟩
  exact decidable_bands hw I k

theorem place (hw : RightWay M S) (k : ℕ) (G : List ℚ)
    (hy : (locateAll M S I k G).yes=true) :
    ∃ x ∈ Fiber.interval (locateAll M S I k G).window, Legal M S I x := by
  rw [locateAll] at hy ⊢
  cases he : selectPoint M S I G with
  | some r => exact ⟨r,⟨le_rfl,le_rfl⟩,selected hw G he⟩
  | none =>
    rw [he] at hy
    obtain ⟨h₀,x,hx,hh⟩ := walk_window (routed hw) k hy
    exact ⟨x,hx,h₀ hx,hh⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.valid_at
#print axioms Kasumi.Condition.selected
#print axioms Kasumi.Condition.verdict
#print axioms Kasumi.Condition.place
