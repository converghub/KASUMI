import ConditionSweep

/-! The winners preserve the complete feasible set, including emptiness. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {J K : Box ℚ} {l u : ℝ} {B : ℕ → Box ℚ} {right : Bool}

variable {f g b : Band} {d : Ordering}

variable {p : Pol}

variable {ι : Type} {F : ι → Band} {U : List ι}

def subsetTwo (L : System n) (I : Box ℚ) (F : ι → Band) : List ι → List ι
  | [] => []
  | u::us => [sweepSide L I F false u us,sweepSide L I F true u us]

theorem subset_two (I : Box ℚ) (hw : RightWay L (U.map F)) :
    (subsetTwo L I F U).length≤2 ∧ subsetTwo L I F U⊆U := by
  cases U with
  | nil => simp [subsetTwo]
  | cons u us =>
    refine ⟨le_rfl,?_⟩
    intro t ht
    rw [subsetTwo] at ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · exact (sweeps I false hw).1
    exact (sweeps I true hw).1

theorem subset_exact (I : Box ℚ) (hw : RightWay L (U.map F)) (x : ℝ) :
    Legal L (U.map F) I x ↔ Legal L ((subsetTwo L I F U).map F) I x := by
  constructor
  · rintro ⟨hx,hh,h⟩
    exact ⟨hx,hh,fun b hb => h b (List.map_subset F (subset_two I hw).2 hb)⟩
  cases U with
  | nil => exact fun h => h
  | cons u us =>
    rintro ⟨hx,hh,h⟩
    refine ⟨hx,hh,?_⟩
    simp only [subsetTwo,List.map_cons,List.map_nil,List.forall_mem_cons,
      List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true] at h
    intro b hb
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    exact (edge_iff _ _).mpr ⟨(sweeps I false hw).2 v hv x hx hh ((edge_iff _ _).mp h.1).1,
      (sweeps I true hw).2 v hv x hx hh ((edge_iff _ _).mp h.2).2⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.subset_two
#print axioms Kasumi.Condition.subset_exact
