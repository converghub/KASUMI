import ConditionPivots

/-! A polynomial level set cannot contain a nontrivial plateau unless its defining polynomial vanishes identically. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {J K : Box ℚ} {l u : ℝ} {B : ℕ → Box ℚ} {right : Bool}

variable {f g b : Band} {d : Ordering}

variable {p : Pol}

theorem no_plateau (h : x<y) (hp : leading p) (h₀ : ∀ z∈Set.Ioo x y, E p z=0) :
    False := by
  suffices aux : ∀ k (q : Pol), q.length≤k → leading q → (∀ z∈Set.Ioo x y, E q z=0) → False from
    aux p.length p le_rfl hp h₀
  intro k
  induction k with
  | zero =>
    intro q hq hh
    have he := List.length_eq_zero_iff.mp (show q.length=0 by omega)
    simp [he,leading] at hh
  | succ k ih =>
    intro p hk hp h₀
    cases p with
    | nil => exact hp
    | cons a p =>
      cases p with
      | nil =>
        obtain ⟨z,hz⟩ := exists_between h
        have he := h₀ z hz
        simp [E] at he
        exact hp he
      | cons b q =>
        refine ih (slope (a::b::q)) ?_ ?_ ?_
        · rw [slope_length]
          omega
        · simp only [leading] at hp
          rw [Fiber.slope,leading]
          exact mul_ne_zero hp (by positivity)
        intro z hz
        have hf : E (a::b::q) =ᶠ[𝓝 z] (fun _ => 0) :=
          (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hz)).mono (fun t ht => h₀ t ht)
        exact (differentiates (a::b::q) z).unique
          ((hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq hf)

def sideWall (right : Bool) (b : Band) := if right then low b else high b

theorem edge_mono (hw : AntitoneOn (E b.p) {x | Fits L x}) (hx : Fits L x) (hy : Fits L y)
    (hv : if right then x≤y else y≤x) : E (sideWall right b) y ≤ E (sideWall right b) x := by
  cases right <;> simp [sideWall,low,high,added,scaled,E] at hv ⊢
  · linarith only [hw hy hx hv]
  exact hw hx hy hv

theorem edge_iff (b : Band) (x : ℝ) :
    Holds b x ↔ 0≤E (sideWall false b) x ∧ 0≤E (sideWall true b) x := by
  simp [Holds,sideWall,low,high,added,scaled,E,←sub_eq_add_neg,sub_nonneg,and_comm]

theorem inner_psd (hx : Fits L x) (hy : Fits L y) (hz : z∈Set.Ioo x y) : Fits L z :=
  (convexity (L:=L) (S:=[]) (by simp [RightWay]) ⟨hx,by simp⟩ ⟨hy,by simp⟩
    (Set.Ioo_subset_Icc_self hz)).1

end Kasumi.Condition
#print axioms Kasumi.Condition.no_plateau
#print axioms Kasumi.Condition.edge_mono
#print axioms Kasumi.Condition.edge_iff
#print axioms Kasumi.Condition.inner_psd
