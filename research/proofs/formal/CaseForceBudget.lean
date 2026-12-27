import CaseForceBudgetBounds

/-! Sensitivity of one frozen affine load to independent nearest writes.

The exact input x can in particular be a vector of differences of
finite face rates. The stored choice a is fixed, b lists the other
nearest value at each tie, and b = a at every unique nearest entry.
The final scalar is accumulated exactly and rounded once. The weight
can include the conversion to physical units, and the bias can include
a fixed reference term. No change is allowed in the stencil, predictor,
coefficients or pressure solve. -/
noncomputable section
namespace Kasumi.CaseForce.Budget
open Kasumi.CaseForce.Binary64

variable {ι : Type*} {x a b : ι → ℝ}

def Alternatives (x a b : ι → ℝ) :=
  ∀ i z, Nearest (x i) z ↔ z = a i ∨ z = b i

theorem other_value {u v w : ℝ} (hv : Nearest u v) (hw : Nearest u w) (h : w ≠ v) :
    w = 2*u-v := by
  have he := le_antisymm (hv.2 w hw.1) (hw.2 v hv.1)
  rcases abs_eq_abs.mp he with same | opp
  · exact (h (by linarith)).elim
  linarith

/-- It suffices to exhibit the two distinct nearest endpoints, or a
single strict nearest point duplicated in the table. -/
theorem alternatives (h : ∀ i, (StrictRN (x i) (a i) ∧ b i = a i) ∨
    (Nearest (x i) (a i) ∧ Nearest (x i) (b i) ∧ b i ≠ a i)) :
    Alternatives x a b := by
  intro i z
  rcases h i with ⟨ha,he⟩ | ⟨ha,hb,hd⟩
  · rw [he,or_self]
    constructor
    · intro hz
      by_contra hne
      exact (not_lt.mpr (hz.2 _ ha.1)) (ha.2 _ hz.1 hne)
    rintro rfl
    exact (strict_nearest ha).1
  constructor
  · intro hz
    by_cases same : z = a i
    · exact .inl same
    exact .inr ((other_value ha hz same).trans (other_value ha hb hd).symm)
  rintro (rfl | rfl)
  · exact ha
  exact hb

def effect (weight a b : ι → ℝ) (i : ι) := weight i * (b i-a i)

variable [Fintype ι] {N P U V : Finset ι} {k : ℕ}

def affine (bias : ℝ) (weight y : ι → ℝ) := bias + ∑ i, weight i * y i

def changed (a y : ι → ℝ) := Finset.univ.filter (fun i => y i ≠ a i)

def allowed (x a : ι → ℝ) (k : ℕ) (y : ι → ℝ) :=
  (∀ i, Nearest (x i) (y i)) ∧ (changed a y).card ≤ k

def accepts (bias : ℝ) (weight x a : ι → ℝ) (C : Set ℝ) (k : ℕ) :=
  ∀ y, allowed x a k y → affine bias weight y ∈ C

/-- A count of changed values, ignoring any duplicate alternatives. -/
def firstFailure (bias : ℝ) (weight x a : ι → ℝ) (C : Set ℝ) (n : ℕ) :=
  IsLeast {j : ℕ | ∃ y, (∀ i, Nearest (x i) (y i)) ∧
    (changed a y).card = j ∧ affine bias weight y ∉ C} n

section
variable [DecidableEq ι]

def toggle (a b : ι → ℝ) (S : Finset ι) (i : ι) :=
  if i ∈ S then b i else a i

theorem toggle_load (bias : ℝ) (weight a b : ι → ℝ) (S : Finset ι) :
    affine bias weight (toggle a b S) = reading (affine bias weight a) (effect weight a b) S := by
  have ht := Finset.sum_ite_mem Finset.univ S (effect weight a b)
  rw [Finset.univ_inter] at ht
  rw [reading,← ht,affine,affine,add_assoc,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp only [toggle,if_pos hi,effect]
    ring
  simp [toggle,hi]

theorem toggle_allowed (h : Alternatives x a b) {S : Finset ι} (hs : S.card ≤ k) :
    allowed x a k (toggle a b S) := by
  constructor
  · intro i
    apply (h i _).mpr
    by_cases hi : i ∈ S <;> simp [toggle,hi]
  refine (Finset.card_le_card ?_).trans hs
  intro i hi
  by_contra hn
  exact (Finset.mem_filter.mp hi).2 (if_neg hn)

theorem complete (h : Alternatives x a b) (y : ι → ℝ) (hy : ∀ i, Nearest (x i) (y i)) :
    y = toggle a b (changed a y) := by
  funext i
  by_cases he : y i = a i
  · simp [toggle,changed,he]
  have hb := ((h i _).mp (hy i)).resolve_left he
  simp [toggle,changed,he,hb,show b i ≠ a i by rwa [← hb]]

end

/-- Exact equivalence between subsets and nearest fields, including
indices for which the two alternatives coincide. -/
theorem reduce (bias : ℝ) (weight : ι → ℝ) (h : Alternatives x a b) (C : Set ℝ) (k : ℕ) :
    accepts bias weight x a C k ↔ robust (affine bias weight a) (effect weight a b) C k := by
  classical
  constructor
  · intro ok S hs
    rw [← toggle_load]
    exact ok _ (toggle_allowed h hs)
  intro ok y hy
  have key := toggle_load bias weight a b (changed a y)
  rw [← complete h y hy.1] at key
  rw [key]
  exact ok _ hy.2

theorem all_iff (bias : ℝ) (weight : ι → ℝ) (h : Alternatives x a b)
    (ends : Ends (effect weight a b) k N P) {C : Set ℝ} (hc : Set.OrdConnected C) :
    accepts bias weight x a C k ↔
      both (affine bias weight a) (effect weight a b) C N P := by
  rw [reduce bias weight h,interval_iff _ ends hc]

/-- Two attained scalar extrema decide a single final ties-to-even value. -/
theorem all_even (bias : ℝ) (weight : ι → ℝ) (h : Alternatives x a b)
    (ends : Ends (effect weight a b) k N P) (target : ℝ) :
    (∀ y, allowed x a k y → RoundEven (affine bias weight y) target) ↔
      RoundEven (reading (affine bias weight a) (effect weight a b) N) target ∧
      RoundEven (reading (affine bias weight a) (effect weight a b) P) target :=
  all_iff bias weight h ends (even_interval target)

theorem all_words (bias : ℝ) (weight : ι → ℝ) (h : Alternatives x a b)
    (ends : Ends (effect weight a b) k N P) (target : ℝ) (negativeZero : Bool) :
    accepts bias weight x a (wordCell target negativeZero) k ↔
      both (affine bias weight a) (effect weight a b) (wordCell target negativeZero) N P :=
  all_iff bias weight h ends (word_interval target negativeZero)

theorem zero_changes (a y : ι → ℝ) : (changed a y).card = 0 ↔ y = a := by
  rw [Finset.card_eq_zero]
  constructor
  · intro h
    funext i
    by_contra hn
    have hi : i ∈ changed a y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
    rw [h] at hi
    exact Finset.not_mem_empty _ hi
  rintro rfl
  simp [changed]

theorem initial_failure (bias : ℝ) (weight : ι → ℝ) (h : Alternatives x a b) (C : Set ℝ) :
    firstFailure bias weight x a C 0 ↔ affine bias weight a ∉ C := by
  constructor
  · rintro ⟨⟨y,_,hs,hx⟩,_⟩
    rw [(zero_changes a y).mp hs] at hx
    exact hx
  intro ha
  exact ⟨⟨a,fun i => (h i _).mpr (.inl rfl),(zero_changes a a).mpr rfl,ha⟩,
    fun {_} _ => Nat.zero_le _⟩

theorem failure_step (bias : ℝ) (weight : ι → ℝ) (x a : ι → ℝ) (C : Set ℝ) (k : ℕ) :
    firstFailure bias weight x a C (k+1) ↔
    accepts bias weight x a C k ∧ ¬ accepts bias weight x a C (k+1) := by
  constructor
  · rintro ⟨⟨y,hy,hs,hx⟩,minimal⟩
    refine ⟨?_,fun ok => hx (ok y ⟨hy,hs.le⟩)⟩
    intro z hz
    by_contra bad
    exact (Nat.not_succ_le_self k) ((minimal ⟨z,hz.1,rfl,bad⟩).trans hz.2)
  rintro ⟨ok,bad⟩
  unfold accepts at bad
  push_neg at bad
  obtain ⟨y,hy,hx⟩ := bad
  have large : ∀ z, (∀ i, Nearest (x i) (z i)) →
      affine bias weight z ∉ C → k+1 ≤ (changed a z).card :=
    fun z hz he => Nat.succ_le_of_lt (lt_of_not_ge (fun h => he (ok z ⟨hz,h⟩)))
  refine ⟨⟨y,hy.1,le_antisymm hy.2 (large y hy.1 hx),hx⟩,?_⟩
  rintro j ⟨z,hz,rfl,ht⟩
  exact large z hz ht

/-- Exact minimum number of nearest writes to change before the scalar
leaves a chosen interval. This includes the final rounded word cell. -/
theorem first_failure (bias : ℝ) (weight : ι → ℝ) (h : Alternatives x a b)
    (ends : Ends (effect weight a b) k N P) (next : Ends (effect weight a b) (k+1) U V)
    {C : Set ℝ} (hc : Set.OrdConnected C) :
    firstFailure bias weight x a C (k+1) ↔
      both (affine bias weight a) (effect weight a b) C N P ∧
      ¬ both (affine bias weight a) (effect weight a b) C U V := by
  rw [failure_step,all_iff bias weight h ends hc,all_iff bias weight h next hc]

/-- At the first failing budget an extremizing subset supplies actual
nearest writes, all of its toggles count, and no cheaper field can fail. -/
theorem failure_witness [DecidableEq ι] (bias : ℝ) (weight : ι → ℝ)
    (h : Alternatives x a b)
    (ends : Ends (effect weight a b) k N P) (next : Ends (effect weight a b) (k+1) U V)
    {C : Set ℝ} (hc : Set.OrdConnected C)
    (ok : both (affine bias weight a) (effect weight a b) C N P)
    (bad : ¬ both (affine bias weight a) (effect weight a b) C U V) :
    ∃ S : Finset ι, (S = U ∨ S = V) ∧ S.card = k+1 ∧
      allowed x a (k+1) (toggle a b S) ∧ (changed a (toggle a b S)).card = k+1 ∧
      affine bias weight (toggle a b S) ∉ C ∧
      ∀ y, (∀ i, Nearest (x i) (y i)) →
        affine bias weight y ∉ C → k+1 ≤ (changed a y).card := by
  have hf := (first_failure bias weight h ends next hc).mpr ⟨ok,bad⟩
  obtain ⟨S,hs,sz,hv,_⟩ := witness _ ends next hc ok bad
  have ht := toggle_allowed h sz.le
  have out : affine bias weight (toggle a b S) ∉ C := by
    rw [toggle_load]
    exact hv
  exact ⟨S,hs,sz,ht,le_antisymm ht.2 (hf.2 ⟨_,ht.1,rfl,out⟩),out,
    fun y hy hy' => hf.2 ⟨y,hy,rfl,hy'⟩⟩

end Kasumi.CaseForce.Budget
#print axioms Kasumi.CaseForce.Budget.other_value
#print axioms Kasumi.CaseForce.Budget.alternatives
#print axioms Kasumi.CaseForce.Budget.toggle_load
#print axioms Kasumi.CaseForce.Budget.toggle_allowed
#print axioms Kasumi.CaseForce.Budget.complete
#print axioms Kasumi.CaseForce.Budget.reduce
#print axioms Kasumi.CaseForce.Budget.all_iff
#print axioms Kasumi.CaseForce.Budget.all_even
#print axioms Kasumi.CaseForce.Budget.all_words
#print axioms Kasumi.CaseForce.Budget.zero_changes
#print axioms Kasumi.CaseForce.Budget.initial_failure
#print axioms Kasumi.CaseForce.Budget.failure_step
#print axioms Kasumi.CaseForce.Budget.first_failure
#print axioms Kasumi.CaseForce.Budget.failure_witness
