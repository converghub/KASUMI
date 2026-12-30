import ImpactSurfaceChange

/-! Finite families can cross and can even coincide. Their stresses are summed on the exposed jump, with each label contributing its own orientation. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Surface
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

variable {α β : Type}
structure Layer (α : Type) where
  sheet : Sheet
  energy : Energy sheet
  tag : α → ℝ

def presents (p : Patch α) (W : β → Layer α) (A : Set X) :=
  ∀ b, Represents p (W b).tag (graph (W b).sheet) A

def packet (B : Layer α) (f : Function3) := encoded (graph B.sheet) f B.tag

variable {F : β → Edge α → ℝ} {p : Patch α}

theorem regular_zero (p : Patch α) : RegularFaces 0 p := by
  induction p with
  | leaf => trivial
  | split g l r hl hr => exact ⟨hl,hr,nice continuous_const⟩

theorem regular_sum (s : Finset β) (hf : ∀ b, RegularFaces (F b) p) :
    RegularFaces (fun e => ∑ b ∈ s, F b e) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regular_zero p
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact regular_add (hf b) ih

theorem surface_sum (s : Finset β) (hf : ∀ b, RegularFaces (F b) p)
    {φ : Scalar} (ht : Test φ) :
    surface p (fun e => ∑ b ∈ s, F b e) φ = ∑ b ∈ s, surface p (F b) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using surface_zero p φ
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    rw [surface_add (hf b) (regular_sum s hf) (nice ht.smooth.continuous) ht.cpt,ih]

variable [Fintype β] {W : β → Layer α} {A : Set X}

theorem superpose (h : presents p W A) (f : β → Function3)
    (hf : ∀ b, Continuous (f b)) {φ : Scalar} (ht : Test φ) (hs : tsupport φ ⊆ A) :
    surface p (fun e => ∑ b, packet (W b) (f b) e) φ =
      ∑ b, area (graph (W b).sheet) (f b) φ := by
  have he (b : β) : RegularFaces (packet (W b) (f b)) p :=
    encoded_regular _ _ (hf b) p
  rw [surface_sum _ he ht]
  exact Finset.sum_congr rfl fun b _ => recombine (h b) (hf b) ht hs

end Kasumi.Impact.Atlas.Surface
#print axioms Kasumi.Impact.Atlas.Surface.regular_zero
#print axioms Kasumi.Impact.Atlas.Surface.regular_sum
#print axioms Kasumi.Impact.Atlas.Surface.surface_sum
#print axioms Kasumi.Impact.Atlas.Surface.superpose
