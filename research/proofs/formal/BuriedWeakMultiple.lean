import BuriedWeakThreshold

/-! With deterministic coordinatewise errors, every probe can be adversarially perturbed at once. The midpoint witness may use different errors on different channels. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
variable {α β : Type*} (history : Bool → α) (measure : Bool → β → ℝ)
    (target : Bool → ℝ) (ε : β → ℝ)

def arrayRisk : Set ℝ :=
  {R | ∃ est : α → (β → ℝ) → ℝ, ∀ e z, (∀ k, |z k-measure e k| ≤ ε k) →
      |target e-est (history e) z| ≤ R}

theorem array_resolved (hn : ∀ k, 0 ≤ ε k)
    (h : ∃ k, 2*ε k < |measure true k-measure false k|) :
    IsLeast (arrayRisk history measure target ε) 0 := by
  obtain ⟨k,hk⟩ := h
  let est : α → (β → ℝ) → ℝ := fun _ z =>
    if |z k-measure false k| ≤ ε k then target false else target true
  constructor
  · refine ⟨est,?_⟩
    intro e z hz
    cases e with
    | false => simp [est,hz k]
    | true =>
      have he : ¬|z k-measure false k| ≤ ε k := by
        intro h'
        obtain ⟨h₁,h₂⟩ := abs_le.mp (hz k)
        obtain ⟨h₃,h₄⟩ := abs_le.mp h'
        exact not_le.mpr hk (abs_le.mpr ⟨by linarith,by linarith⟩)
      simp [est,he]
  rintro R ⟨g,hg⟩
  exact (abs_nonneg _).trans (hg false (measure false) fun j => by simpa using hn j)

theorem array_aliased (he : history false = history true)
    (ht : target true ≤ target false) (h : ∀ k, |measure true k-measure false k| ≤ 2*ε k) :
    IsLeast (arrayRisk history measure target ε) ((target false-target true)/2) := by
  let mid := (target false+target true)/2
  constructor
  · refine ⟨fun _ _ => mid,?_⟩
    intro e z _
    cases e <;> rw [abs_le] <;> unfold mid <;> constructor <;> linarith
  rintro R ⟨est,hest⟩
  let z := fun k => (measure false k+measure true k)/2
  have hz (e : Bool) (k : β) : |z k-measure e k| ≤ ε k := by
    have hk := abs_le.mp (h k)
    cases e <;> rw [abs_le] <;> unfold z <;> constructor <;> linarith
  have h₁ := (le_abs_self _).trans (hest false z (hz false))
  have h₂ := (neg_le_abs _).trans (hest true z (hz true))
  rw [he] at h₁
  linarith

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.array_resolved
#print axioms Kasumi.BuriedWeak.array_aliased
