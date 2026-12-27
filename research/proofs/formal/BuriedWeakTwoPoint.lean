import BuriedWeakSpinError

/-! Sharp transition for a noisy extra measurement on two states with identical histories. Equality at the threshold belongs to the indistinguishable case. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
variable {α : Type*} (history : Bool → α) (measure target : Bool → ℝ) (ε : ℝ)

def twoPoint : Set ℝ :=
  {R | ∃ est : α → ℝ → ℝ, ∀ e z, |z-measure e| ≤ ε →
      |target e-est (history e) z| ≤ R}

theorem two_resolved (hn : 0 ≤ ε) (h : 2*ε < measure true-measure false) :
    IsLeast (twoPoint history measure target ε) 0 := by
  let est : α → ℝ → ℝ := fun _ z =>
    if |z-measure false| ≤ ε then target false else target true
  constructor
  · refine ⟨est,?_⟩
    intro e z hz
    cases e with
    | false => simp [est,hz]
    | true =>
      have he : ¬|z-measure false| ≤ ε := by
        intro h'
        have h₁ := (abs_le.mp hz).1
        have h₂ := (abs_le.mp h').2
        linarith
      simp [est,he]
  rintro R ⟨g,hg⟩
  exact (abs_nonneg _).trans (hg false (measure false) (by simpa))

theorem two_aliased (he : history false = history true)
    (hm : measure false ≤ measure true) (ht : target true ≤ target false)
    (h : measure true-measure false ≤ 2*ε) :
    IsLeast (twoPoint history measure target ε) ((target false-target true)/2) := by
  let mid := (target false+target true)/2
  constructor
  · refine ⟨fun _ _ => mid,?_⟩
    intro e z _
    cases e <;> rw [abs_le] <;> unfold mid <;> constructor <;> linarith
  rintro R ⟨est,hest⟩
  let z := (measure false+measure true)/2
  have hz₁ : |z-measure false| ≤ ε := by rw [abs_le]; unfold z; constructor <;> linarith
  have hz₂ : |z-measure true| ≤ ε := by rw [abs_le]; unfold z; constructor <;> linarith
  have h₁ := (le_abs_self _).trans (hest false z hz₁)
  have h₂ := (neg_le_abs _).trans (hest true z hz₂)
  rw [he] at h₁
  linarith

theorem two_optimal (he : history false = history true)
    (hm : measure false ≤ measure true) (ht : target true ≤ target false)
    (hn : 0 ≤ ε) :
    IsLeast (twoPoint history measure target ε)
      (if 2*ε < measure true-measure false then 0 else (target false-target true)/2) := by
  split
  · exact two_resolved history measure target ε hn ‹_›
  exact two_aliased history measure target ε he hm ht (le_of_not_gt ‹_›)

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.two_resolved
#print axioms Kasumi.BuriedWeak.two_aliased
#print axioms Kasumi.BuriedWeak.two_optimal
