import GeneralRecoveryNoisy

/-! A box intersected with an uncertain total. Input bounds already
incorporate any signs required of the true state. -/
noncomputable section
namespace Kasumi.General.Recovery.Slab
open scoped Classical
open Finset

variable {ι : Type*} [Fintype ι]

def Member (lo hi : ι → ℝ) (T δ : ℝ) (x : ι → ℝ) : Prop :=
  (∀ i, lo i ≤ x i ∧ x i ≤ hi i) ∧ |(∑ i, x i) - T| ≤ δ

def Consistent (lo hi : ι → ℝ) (T δ : ℝ) : Prop :=
  (∀ i, lo i ≤ hi i) ∧ 0 ≤ δ ∧ (∑ i, lo i) ≤ T + δ ∧ T - δ ≤ ∑ i, hi i

def low (lo hi : ι → ℝ) (T δ : ℝ) (i : ι) :=
  max (lo i) (T - δ - (∑ j, hi j) + hi i)

def high (lo hi : ι → ℝ) (T δ : ℝ) (i : ι) :=
  min (hi i) (T + δ - (∑ j, lo j) + lo i)

variable {lo hi x : ι → ℝ} {T δ : ℝ}

theorem consistent_iff :
    Consistent lo hi T δ ↔ ∃ x, Member lo hi T δ x := by
  constructor
  · rintro ⟨order, nonneg, lower, upper⟩
    let t := max (∑ i, lo i) (min T (∑ i, hi i))
    have hu : t ≤ ∑ i, hi i :=
      max_le (sum_le_sum fun i _ => order i) (min_le_right _ _)
    obtain ⟨x, hx, box⟩ := fit_sum lo hi t order (le_max_left _ _) hu
    refine ⟨x, box, abs_le.mpr ?_⟩
    have a : T - δ ≤ t :=
      le_max_of_le_right (le_min (sub_le_self _ nonneg) upper)
    have b : t ≤ T + δ :=
      max_le lower ((min_le_left _ _).trans (le_add_of_nonneg_right nonneg))
    rw [hx]
    constructor <;> linarith only [a, b]
  rintro ⟨x, hx, ht⟩
  have l := sum_le_sum (s := univ) fun i _ => (hx i).1
  have u := sum_le_sum (s := univ) fun i _ => (hx i).2
  refine ⟨fun i => (hx i).1.trans (hx i).2, (abs_nonneg _).trans ht, ?_, ?_⟩
  · linarith only [l, (abs_le.mp ht).2]
  · linarith only [u, (abs_le.mp ht).1]

theorem fixed_sum (v : ι → ℝ) (i : ι) (a : ℝ) :
    ∑ j, Function.update v i a j = (∑ j, v j) - v i + a := by
  have h := sum_update_of_mem (mem_univ i) v (v i)
  rw [Function.update_eq_self] at h
  rw [sum_update_of_mem (mem_univ i)]
  linarith only [h]

theorem marginal (hx : Member lo hi T δ x) (i : ι) :
    low lo hi T δ i ≤ x i ∧ x i ≤ high lo hi T δ i := by
  have l : (∑ j, Function.update lo i (x i) j) ≤ ∑ j, x j := by
    apply sum_le_sum
    intro j _
    by_cases h : j = i
    · subst j; rw [Function.update_self]
    rw [Function.update_of_ne h]
    exact (hx.1 j).1
  have u : (∑ j, x j) ≤ ∑ j, Function.update hi i (x i) j := by
    apply sum_le_sum
    intro j _
    by_cases h : j = i
    · subst j; rw [Function.update_self]
    rw [Function.update_of_ne h]
    exact (hx.1 j).2
  rw [fixed_sum] at l u
  exact ⟨max_le (hx.1 i).1 (by linarith only [u, (abs_le.mp hx.2).1]),
    le_min (hx.1 i).2 (by linarith only [l, (abs_le.mp hx.2).2])⟩

/-- Every intermediate value is attained. The endpoints for distinct
coordinates may require different states. -/
theorem marginal_iff (hc : Consistent lo hi T δ) (i : ι) (a : ℝ) :
    (∃ x, Member lo hi T δ x ∧ x i = a) ↔ low lo hi T δ i ≤ a ∧ a ≤ high lo hi T δ i := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact marginal hx i
  rintro ⟨hl, hu⟩
  obtain ⟨la, al⟩ := max_le_iff.mp hl
  obtain ⟨au, ua⟩ := le_min_iff.mp hu
  have new : Consistent (Function.update lo i a) (Function.update hi i a) T δ := by
    refine ⟨?_, hc.2.1, ?_, ?_⟩
    · intro j
      by_cases h : j = i
      · subst j; simp
      rw [Function.update_of_ne h, Function.update_of_ne h]
      exact hc.1 j
    · rw [fixed_sum]; linarith only [ua]
    · rw [fixed_sum]; linarith only [al]
  obtain ⟨x, hx, ht⟩ := consistent_iff.mp new
  have eq : x i = a := by
    have hi' := hx i
    rw [Function.update_self, Function.update_self] at hi'
    exact le_antisymm hi'.2 hi'.1
  refine ⟨x, ⟨?_, ht⟩, eq⟩
  intro j
  by_cases h : j = i
  · subst j; rw [eq]; exact ⟨la, au⟩
  simpa only [Function.update_of_ne h] using hx j

theorem width (hc : Consistent lo hi T δ) (i : ι) : low lo hi T δ i ≤ high lo hi T δ i := by
  obtain ⟨x,hx⟩ := consistent_iff.mp hc
  exact (marginal hx i).1.trans (marginal hx i).2

theorem attained_iff (i : ι) :
    Consistent lo hi T δ ↔
    (∃ x, Member lo hi T δ x ∧ x i = low lo hi T δ i) ∧
    (∃ x, Member lo hi T δ x ∧ x i = high lo hi T δ i) := by
  constructor
  · intro hc
    exact ⟨(marginal_iff hc i _).mpr ⟨le_rfl, width hc i⟩,
      (marginal_iff hc i _).mpr ⟨width hc i, le_rfl⟩⟩
  rintro ⟨⟨x,hx,_⟩,_⟩
  exact consistent_iff.mpr ⟨x,hx⟩

end Kasumi.General.Recovery.Slab
#print axioms Kasumi.General.Recovery.Slab.consistent_iff
#print axioms Kasumi.General.Recovery.Slab.fixed_sum
#print axioms Kasumi.General.Recovery.Slab.marginal
#print axioms Kasumi.General.Recovery.Slab.marginal_iff
#print axioms Kasumi.General.Recovery.Slab.width
#print axioms Kasumi.General.Recovery.Slab.attained_iff
