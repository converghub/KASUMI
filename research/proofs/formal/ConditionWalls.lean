import ConditionBands

/-! Finite polynomial inequalities can meet the positive semidefinite interval at an isolated irrational point. The local test keeps every potentially active polynomial. -/
namespace Kasumi.Condition
open Cut Fiber Filter

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {ps : List Pol} {B : ℕ → Box ℚ}

def low (b : Band) := plus b.p [-b.lo]
def high (b : Band) := plus [b.hi] (scale (-1) b.p)
def walls : List Band → List Pol
  | [] => []
  | b::S => low b :: high b :: walls S
def Pos (ps : List Pol) (x : ℝ) := ∀ p ∈ ps, 0≤E p x
def fringe (I : Box ℚ) (ps : List Pol) := ps.filter fun p => !(bright p I)
def forbid (ps : List Pol) (I : Box ℚ) := ps.any fun p => bright (scale (-1) p) I

theorem pos_cons {p : Pol} : Pos (p::ps) x ↔ 0≤E p x ∧ Pos ps x :=
  List.forall_mem_cons

theorem wall_iff (S : List Band) (x : ℝ) :
    Pos (walls S) x ↔ ∀ b ∈ S, Holds b x := by
  induction S with
  | nil => simp [walls,Pos]
  | cons b S ih =>
    rw [walls,pos_cons,pos_cons,ih,List.forall_mem_cons,←and_assoc]
    apply and_congr_left
    intro _
    simp [low,high,Holds,added,scaled,E,←sub_eq_add_neg,sub_nonneg]

theorem supports_bands (hx : x ∈ interval I) (he : Zeros (fringe I ps) x) : Pos ps x := by
  intro p hp
  by_cases hg : bright p I=true
  · exact (bright_pos hg hx).le
  exact (he _ (List.mem_filter.mpr ⟨hp,by simp [hg]⟩)).ge

theorem excludes (hf : forbid ps I=true) (hx : x ∈ interval I) : ¬Pos ps x := by
  obtain ⟨p,hp,hb⟩ := List.any_eq_true.mp hf
  have hh := bright_pos hb hx
  rw [scaled,Rat.cast_neg,Rat.cast_one,neg_one_mul,neg_pos] at hh
  exact fun h => (not_le.mpr hh) (h p hp)

theorem rejects (hf : Focus B z) (hn : ¬Pos ps z) : ∀ᶠ k in atTop, forbid ps (B k)=true := by
  unfold Pos at hn
  push_neg at hn
  obtain ⟨p,hp,hv⟩ := hn
  have hh : 0 < E (scale (-1) p) z := by simpa [scaled] using hv
  filter_upwards [bright_eventual _ hf hh] with k hk
  exact List.any_eq_true.mpr ⟨p,hp,hk⟩

theorem fringe_final (hf : Focus B z) (hp : Pos ps z) :
    ∃ P, Zeros P z ∧ ∀ᶠ k in atTop, fringe (B k) ps=P := by
  induction ps with
  | nil => exact ⟨[],by simp [Zeros],Eventually.of_forall fun _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨hh,ht⟩ := pos_cons.mp hp
    obtain ⟨P,hP,hk⟩ := ih ht
    rcases hh.eq_or_lt with he|he
    · refine ⟨p::P,List.forall_mem_cons.mpr ⟨he.symm,hP⟩,?_⟩
      filter_upwards [hk] with k ht
      have hs : ¬bright p (B k)=true := fun h => he.not_lt (bright_pos h (hf.covers k))
      unfold fringe at *
      simp [hs,ht]
    refine ⟨P,hP,?_⟩
    filter_upwards [hk,bright_eventual p hf he] with k ht hb
    unfold fringe at *
    simp [hb,ht]

end Kasumi.Condition
#print axioms Kasumi.Condition.pos_cons
#print axioms Kasumi.Condition.wall_iff
#print axioms Kasumi.Condition.supports_bands
#print axioms Kasumi.Condition.excludes
#print axioms Kasumi.Condition.rejects
#print axioms Kasumi.Condition.fringe_final
