import SparseWindows

/-! An exact equivalence between compatible sensor data and windows in signed powers, with independent sample times. -/
noncomputable section
namespace Kasumi.Buried.Moment.Sparse
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

variable {F G H J : ℝ → ℝ} {U : Finset ℝ} {R₀ R₁ : Finset ℕ} {c b₀ : ℕ → ℝ}

variable {o : ℝ} {I : Finset ℕ} {v : ℝ}

variable {ε τ z₀ : ℕ → ℝ} {t radius : ℝ}

variable (D₀ : ℝ) (u : ℝ → ℝ) (b₁ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

def consistent (o : ℝ) (I : Finset ℕ) (τ ε : ℕ → ℝ) (S : Train a) (z : ℕ → ℝ) :=
  ∀ i∈I, |sensor D₀ u b₁ α o S (τ i) i-z i| ≤ ε i

def reports (o : ℝ) (a : Range) (N : ℕ) (I : Finset ℕ) (τ ε : ℕ → ℝ)
    (H : History a 1) (z : ℕ → ℝ) (S : Train a) :=
  S.points.length=N ∧ history D₀ u b₁ α L hL S 1=H ∧ consistent D₀ u b₁ α o I τ ε S z

variable (ht : ∀ i∈I, 0≤τ i)
include ht

theorem same {H : History a 1} (hs : reports D₀ u b₁ α L hL o a N I τ ε H z₀ S)
    (hh : reports D₀ u b₁ α L hL o a N I τ ε H z₀ T) :
    fits o N I (bands ε) S T := by
  refine ⟨hs.1,hh.1,fun i hi => band_iff.mpr ?_⟩
  have hx := overlapping (hs.2.2 i hi) (hh.2.2 i hi)
  rw [calibrated _ _ _ _ _ _ (ht i hi),calibrated _ _ _ _ _ _ (ht i hi)] at hx
  exact hx

theorem ambiguous (hv : valid I ε) (hf : fits o N I (bands ε) S T) :
    ∃ H z, reports D₀ u b₁ α L hL o a N I τ ε H z S ∧ reports D₀ u b₁ α L hL o a N I τ ε H z T := by
  let z := fun i => (powersAt o S (i+1)+powersAt o T (i+1))/2
  have hm := (observation_iff D₀ u b₁ α L hL (le_refl 1)).mpr (first hv hf)
  refine ⟨_,z,⟨hf.1,hm,?_⟩,hf.2.1,rfl,?_⟩
  · intro i hi
    rw [calibrated _ _ _ _ _ _ (ht i hi)]
    exact (midpoint_observation (x:=powersAt o S (i+1)) (y:=powersAt o T (i+1))
      (band_iff.mp (hf.2.2 i hi))).1
  intro i hi
  rw [calibrated _ _ _ _ _ _ (ht i hi)]
  exact (midpoint_observation (x:=powersAt o S (i+1)) (y:=powersAt o T (i+1))
    (band_iff.mp (hf.2.2 i hi))).2

end Kasumi.Buried.Moment.Sparse
#print axioms Kasumi.Buried.Moment.Sparse.same
#print axioms Kasumi.Buried.Moment.Sparse.ambiguous
