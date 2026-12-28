import TreeOps

/-! A restriction only used for a separate matching rate. The full
problem allows all functions satisfying the adaptive read condition. -/
noncomputable section
namespace Kasumi
open OrderLaw.Oracle
variable {V E : Type}

def LinearRule (a : (V → ℝ) → ℝ) : Prop :=
  ∀ (r s : V → ℝ) (t : ℝ), a (fun i => r i + t * s i) = a r + t * a s

namespace LinearRule
variable {a b : (V → ℝ) → ℝ}

theorem zero (V : Type) : LinearRule (fun _ : V → ℝ => (0:ℝ)) := by
  intro r s t
  simp

theorem add (ha : LinearRule a) (hb : LinearRule b) : LinearRule (fun r => a r + b r) := by
  intro r s t
  dsimp only
  rw [ha,hb]
  ring

theorem mul (ha : LinearRule a) (c : ℝ) : LinearRule (fun r => c * a r) := by
  intro r s t
  dsimp only
  rw [ha]
  ring

theorem sum {I : Type} {f : I → (V → ℝ) → ℝ}
    (s : Finset I) (h : ∀ i, LinearRule (f i)) :
    LinearRule (fun r => ∑ i ∈ s, f i r) := by
  intro r u t
  simp_rw [fun i => h i r u t]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

theorem coordinate (i : V) : LinearRule (fun r : V → ℝ => r i) := by
  intro r s t
  rfl

theorem total (A : Finset V) : LinearRule (Kasumi.total A) :=
  sum (f := fun i r => r i) A coordinate

theorem map_zero (ha : LinearRule a) : a 0 = 0 := by
  have h := ha 0 0 1
  have h0 : (fun i => (0 : V → ℝ) i + 1 * (0 : V → ℝ) i) = (0 : V → ℝ) := by
    funext i; simp
  rw [h0,one_mul] at h
  linarith

theorem expand (ha : LinearRule a) {I : Type} (s : Finset I) (x : I → ℝ)
    (v : I → V → ℝ) :
    a (fun i => ∑ j ∈ s, x j * v j i) = ∑ j ∈ s, x j * a (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using ha.map_zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj,add_comm (x j * _)]
    rw [ha,ih]

end LinearRule

variable [DecidableEq V] [Fintype E]

def LinearCan (G : Net V E) (A : Finset V) (k : ℕ) (D : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (a : Ω → (V → ℝ) → ℝ),
    (∀ j, 0 ≤ μ j) ∧ (∑ j, μ j) = 1 ∧ (∀ j, Reads k (a j)) ∧
    (∀ j, LinearRule (a j)) ∧ ∀ r, Input G r → (∑ j, μ j * loss A (a j) r) ≤ D

namespace LinearCan
variable {G : Net V E} {A : Finset V} {k l : ℕ} {D D' : ℝ}

theorem random (h : LinearCan G A k D) : RandomCan G A k D := by
  obtain ⟨Ω,io,μ,a,hμ,h1,ha,_,he⟩ := h
  exact ⟨Ω,io,μ,a,hμ,h1,ha,he⟩

theorem mono (h : LinearCan G A k D) (hl : k ≤ l) (hD : D ≤ D') :
    LinearCan G A l D' := by
  obtain ⟨Ω,io,μ,a,hμ,h1,ha,hf,he⟩ := h
  exact ⟨Ω,io,μ,a,hμ,h1,fun j => (ha j).weaken hl,hf,fun r hr => (he r hr).trans hD⟩

end LinearCan
end Kasumi
#print axioms Kasumi.LinearRule.expand
#print axioms Kasumi.LinearCan.random
