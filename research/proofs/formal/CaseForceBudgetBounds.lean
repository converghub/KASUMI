import CaseForceBudgetOrder
import CaseForceBudgetCell

/-! Exact worst and best values over every subset of at most k changes.
Membership of every value in an interval requires just two endpoint tests.
The witnesses are themselves legal sets of changes. -/
noncomputable section
namespace Kasumi.CaseForce.Budget
open Kasumi.CaseForce.Binary64

variable {ι : Type*} {d : ι → ℝ} {k : ℕ} {N P U V : Finset ι}

structure Ends (d : ι → ℝ) (k : ℕ) (N P : Finset ι) : Prop where
  lower : Smallest d k N
  upper : Largest d k P

def reading (base : ℝ) (d : ι → ℝ) (S : Finset ι) := base + ∑ i ∈ S, d i

def robust (base : ℝ) (d : ι → ℝ) (C : Set ℝ) (k : ℕ) :=
  ∀ S : Finset ι, S.card ≤ k → reading base d S ∈ C

def both (base : ℝ) (d : ι → ℝ) (C : Set ℝ) (N P : Finset ι) :=
  reading base d N ∈ C ∧ reading base d P ∈ C

/-- The least number of changes needed to leave C. If no change
can leave C, there is no such natural number. -/
def firstExit (base : ℝ) (d : ι → ℝ) (C : Set ℝ) (n : ℕ) :=
  IsLeast {j : ℕ | ∃ S : Finset ι, S.card = j ∧ reading base d S ∉ C} n

theorem no_change (base : ℝ) (d : ι → ℝ) (C : Set ℝ) :
    firstExit base d C 0 ↔ base ∉ C := by
  constructor
  · rintro ⟨⟨S,hs,hx⟩,_⟩
    rw [Finset.card_eq_zero.mp hs,reading,Finset.sum_empty,add_zero] at hx
    exact hx
  intro h
  exact ⟨⟨∅,rfl,by simpa [reading] using h⟩,fun {_} _ => Nat.zero_le _⟩

theorem exit_step (base : ℝ) (d : ι → ℝ) (C : Set ℝ) (k : ℕ) :
    firstExit base d C (k+1) ↔ robust base d C k ∧ ¬robust base d C (k+1) := by
  constructor
  · rintro ⟨⟨S,hs,hx⟩,minimal⟩
    refine ⟨?_,fun h => hx (h S hs.le)⟩
    intro T ht
    by_contra bad
    exact (Nat.not_succ_le_self k) ((minimal ⟨T,rfl,bad⟩).trans ht)
  rintro ⟨ok,bad⟩
  unfold robust at bad
  push_neg at bad
  obtain ⟨S,hs,hx⟩ := bad
  have large : ∀ T : Finset ι, reading base d T ∉ C → k+1 ≤ T.card :=
    fun T ht => Nat.succ_le_of_lt (lt_of_not_ge (fun h => ht (ok T h)))
  refine ⟨⟨S,le_antisymm hs (large S hx),hx⟩,?_⟩
  rintro j ⟨T,rfl,ht⟩
  exact large T ht

variable [Fintype ι]

theorem ends_exist (d : ι → ℝ) (k : ℕ) : ∃ N P, Ends d k N P := by
  obtain ⟨P,hp⟩ := largest_exists d k
  obtain ⟨N,hn⟩ := largest_exists (fun i => -d i) k
  exact ⟨N,P,hn,hp⟩

theorem bounds (base : ℝ) (h : Ends d k N P) (S : Finset ι) (hs : S.card ≤ k) :
    reading base d S ∈ Set.Icc (reading base d N) (reading base d P) :=
  ⟨add_le_add_left (minimize h.lower hs) _,add_le_add_left (maximize h.upper hs) _⟩

theorem sharp (base : ℝ) (h : Ends d k N P) :
    IsLeast {x : ℝ | ∃ S : Finset ι, S.card ≤ k ∧ reading base d S = x} (reading base d N) ∧
    IsGreatest {x : ℝ | ∃ S : Finset ι, S.card ≤ k ∧ reading base d S = x} (reading base d P) := by
  constructor
  · refine ⟨⟨N,h.lower.size,rfl⟩,?_⟩
    rintro _ ⟨S,hs,rfl⟩
    exact (bounds base h S hs).1
  refine ⟨⟨P,h.upper.size,rfl⟩,?_⟩
  rintro _ ⟨S,hs,rfl⟩
  exact (bounds base h S hs).2

theorem interval_iff (base : ℝ) (h : Ends d k N P) {C : Set ℝ} (hc : Set.OrdConnected C) :
    robust base d C k ↔ both base d C N P := by
  constructor
  · exact fun a => ⟨a N h.lower.size,a P h.upper.size⟩
  exact fun a S hs => hc.out a.1 a.2 (bounds base h S hs)

theorem convex_iff (base : ℝ) (h : Ends d k N P) {C : Set ℝ} (hc : Convex ℝ C) :
    robust base d C k ↔ both base d C N P :=
  interval_iff base h hc.ordConnected

theorem strict_iff (base y : ℝ) (h : Ends d k N P) :
    (∀ S : Finset ι, S.card ≤ k → StrictRN (reading base d S) y) ↔
    StrictRN (reading base d N) y ∧ StrictRN (reading base d P) y :=
  interval_iff base h (strict_interval y)

theorem even_iff (base y : ℝ) (h : Ends d k N P) :
    (∀ S : Finset ι, S.card ≤ k → RoundEven (reading base d S) y) ↔
    RoundEven (reading base d N) y ∧ RoundEven (reading base d P) y :=
  interval_iff base h (even_interval y)

theorem word_iff (base y : ℝ) (sign : Bool) (h : Ends d k N P) :
    robust base d (wordCell y sign) k ↔ both base d (wordCell y sign) N P :=
  interval_iff base h (word_interval y sign)

theorem first_iff (base : ℝ) (h : Ends d k N P) (h' : Ends d (k+1) U V)
    {C : Set ℝ} (hc : Set.OrdConnected C) :
    firstExit base d C (k+1) ↔ both base d C N P ∧ ¬both base d C U V := by
  rw [exit_step,interval_iff base h hc,interval_iff base h' hc]

/-- At the first failure, one of the two extremizers is a minimum
cardinality counterexample. No assertion about other budgets is needed. -/
theorem witness (base : ℝ) (h : Ends d k N P) (h' : Ends d (k+1) U V)
    {C : Set ℝ} (hc : Set.OrdConnected C)
    (ok : both base d C N P) (bad : ¬ both base d C U V) :
    ∃ S : Finset ι, (S = U ∨ S = V) ∧ S.card = k+1 ∧ reading base d S ∉ C ∧
      ∀ T : Finset ι, reading base d T ∉ C → S.card ≤ T.card := by
  have he := (first_iff base h h' hc).mpr ⟨ok,bad⟩
  have e : ∃ S : Finset ι, (S = U ∨ S = V) ∧ S.card ≤ k+1 ∧ reading base d S ∉ C := by
    by_cases hu : reading base d U ∈ C
    · exact ⟨V,.inr rfl,h'.upper.size,fun hv => bad ⟨hu,hv⟩⟩
    exact ⟨U,.inl rfl,h'.lower.size,hu⟩
  obtain ⟨S,hs,hk,hout⟩ := e
  exact ⟨S,hs,le_antisymm hk (he.2 ⟨S,rfl,hout⟩),hout,
    fun T ht => hk.trans (he.2 ⟨T,rfl,ht⟩)⟩

end Kasumi.CaseForce.Budget
#print axioms Kasumi.CaseForce.Budget.no_change
#print axioms Kasumi.CaseForce.Budget.exit_step
#print axioms Kasumi.CaseForce.Budget.ends_exist
#print axioms Kasumi.CaseForce.Budget.bounds
#print axioms Kasumi.CaseForce.Budget.sharp
#print axioms Kasumi.CaseForce.Budget.interval_iff
#print axioms Kasumi.CaseForce.Budget.convex_iff
#print axioms Kasumi.CaseForce.Budget.strict_iff
#print axioms Kasumi.CaseForce.Budget.even_iff
#print axioms Kasumi.CaseForce.Budget.word_iff
#print axioms Kasumi.CaseForce.Budget.first_iff
#print axioms Kasumi.CaseForce.Budget.witness
