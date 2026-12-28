import Recovery
import Mathlib.Data.Fintype.BigOperators

/-! Worst-case *expected absolute error*, not a deterministic guarantee.
The input is fixed before the private seed is drawn. The query budget
holds for every seed, not only in expectation. -/
noncomputable section
namespace Kasumi
open OrderLaw.Oracle (Reads reads_on)

variable {V E : Type} [DecidableEq V] [Fintype E]

def Input (G : Net V E) (r : V → ℝ) : Prop :=
  (∃ f, Fits G f ∧ div G f = r) ∧ ∀ i, |r i| ≤ 1

theorem Input.neg {G : Net V E} {r : V → ℝ} (h : Input G r) : Input G (-r) := by
  obtain ⟨⟨f,hf,rfl⟩,hr⟩ := h
  obtain ⟨ht,hop⟩ := reverse_report (err := fun _ => 0) (z := div G f)
    (show Report G (fun _ => 0) f (div G f) from ⟨hf, fun i => by simp⟩)
  exact ⟨⟨-f,ht.1,funext fun i => by simpa [total] using hop {i}⟩,fun i => by simpa using hr i⟩

def loss (A : Finset V) (a : (V → ℝ) → ℝ) (r : V → ℝ) := |total A r - a r|

def RandomCan (G : Net V E) (A : Finset V) (k : ℕ) (D : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (a : Ω → (V → ℝ) → ℝ),
    (∀ j, 0 ≤ μ j) ∧ (∑ j, μ j) = 1 ∧ (∀ j, Reads k (a j)) ∧
    ∀ r, Input G r → (∑ j, μ j * loss A (a j) r) ≤ D

/-- Optimal shrinkage candidate for m equal slices of capacity C. -/
def shrink (m : ℕ) (C : ℝ) := (m:ℝ)*C/(m+1 : ℝ)

omit [DecidableEq V] in
private theorem uniform_sum {A : Finset V} {r : V → ℝ} {C u : ℝ}
    (hr : ∀ i, |r i| ≤ 1) (ht : |total A r| ≤ C)
    (hu : 0 ≤ u) (hun : u ≤ A.card)
    (huC : ((A.card:ℝ)-u)*C = A.card*u) :
    ∑ i ∈ A, |total A r - u*r i| ≤ A.card*u := by
  let F := total A r
  have hf : ∑ i ∈ A, r i = F := rfl
  by_cases h : |F| ≤ u
  · calc
      _ ≤ ∑ i ∈ A, (u - F*r i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have t1 := mul_nonneg (sub_nonneg.mpr (abs_le'.mp h).2)
          (sub_nonneg.mpr (abs_le.mp (hr i)).2)
        have t2 := mul_nonneg (sub_nonneg.mpr (abs_le.mp h).2)
          (sub_nonneg.mpr (abs_le'.mp (hr i)).2)
        change |F - u*r i| ≤ _
        rw [abs_sub_le_iff]
        constructor <;> linarith only [t1,t2]
      _ ≤ _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hf]
        exact sub_le_self _ (mul_self_nonneg F)
  · have hh := le_of_not_ge h
    have hb := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hun)
    rw [huC] at hb
    rcases le_total 0 F with hp|hp
    · rw [abs_of_nonneg hp] at hh
      change ((A.card:ℝ) - u)*|F| ≤ _ at hb
      rw [abs_of_nonneg hp] at hb
      have hpos (i : V) : 0 ≤ F - u*r i := sub_nonneg.mpr
        ((mul_le_of_le_one_right hu (abs_le.mp (hr i)).2).trans hh)
      change ∑ i ∈ A, |F - u*r i| ≤ _
      simp_rw [abs_of_nonneg (hpos _)]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hf]
      linarith only [hb]
    · rw [abs_of_nonpos hp] at hh
      change ((A.card:ℝ) - u)*|F| ≤ _ at hb
      rw [abs_of_nonpos hp] at hb
      have hneg (i : V) : F - u*r i ≤ 0 := by
        have t := mul_le_of_le_one_right hu (abs_le'.mp (hr i)).2
        linarith only [t,hh]
      change ∑ i ∈ A, |F - u*r i| ≤ _
      simp_rw [abs_of_nonpos (hneg _)]
      rw [Finset.sum_neg_distrib,Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, hf]
      linarith only [hb]

/-- Sample one cell uniformly in A and scale its value. -/
theorem random_upper {G : Net V E} {A : Finset V} {m : ℕ} (hA : 0 < A.card)
    (hcap : (A.card:ℝ) = m * cut G A) : RandomCan G A 1 (shrink m (cut G A)) := by
  let N : ℝ := A.card
  let u := shrink m (cut G A)
  have hn : 0 < N := Nat.cast_pos.mpr hA
  have hm : 0 < (m:ℝ)+1 := by positivity
  have hid : u * ((m:ℝ)+1) = N := (div_mul_cancel₀ _ hm.ne').trans hcap.symm
  have hu : 0 ≤ u := by
    unfold u shrink
    rw [← hcap]
    exact div_nonneg hn.le hm.le
  have hun : u ≤ N := by
    linarith only [hid, mul_nonneg hu (Nat.cast_nonneg (α := ℝ) m)]
  have huC : (N-u)*cut G A = N*u := by
    calc
      _ = u*((m:ℝ)*cut G A) := by rw [show N-u = u*m by linarith only [hid]]; ring
      _ = _ := by rw [← hcap]; exact mul_comm _ _
  refine ⟨↥A, inferInstance, fun _ => N⁻¹, fun i r => u*r i, fun _ => inv_nonneg.mpr hn.le,
    ?_, ?_, ?_⟩
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
    exact mul_inv_cancel₀ hn.ne'
  · intro i
    apply reads_on (s := {i.val}) (by simp)
    exact fun _ _ h => congrArg (u * ·) (h i (Finset.mem_singleton_self i.val))
  · rintro r ⟨⟨f,hf,rfl⟩,hr⟩
    rw [← Finset.mul_sum]
    unfold loss
    rw [Finset.sum_coe_sort A (fun i => |total A (div G f) - u*(div G f i)|)]
    exact (inv_mul_le_iff₀ hn).mpr (uniform_sum hr (cut_bound hf A) hu hun huC)

end Kasumi
#print axioms Kasumi.random_upper
