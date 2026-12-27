import HigherArc

/-! Simultaneous deterministic errors may be coupled. It suffices that the admissible set is closed, solid and midpoint-convex. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {F : ι → Jet} {U : Set (ι → ℝ)} {e : ι → ℝ}

structure Noise (U : Set (ι → ℝ)) : Prop where
  closed : IsClosed U
  silent : 0∈U
  solid : ∀ x∈U, ∀ y, (∀ i, |y i|≤|x i|) → y∈U
  center : ∀ x∈U, ∀ y∈U, (fun i => (x i+y i)/2)∈U

def box (e : ι → ℝ) := {x : ι → ℝ | ∀ i, |x i|≤e i}
def half (x y : ι → ℝ) := fun i => (x i-y i)/2

theorem box_noise (h : ∀ i, 0≤e i) : Noise (box e) := by
  constructor
  · have he : box e=⋂ i, {x : ι → ℝ | |x i|≤e i} := by ext; simp [box]
    rw [he]
    exact isClosed_iInter fun i => isClosed_le (continuous_apply i).abs continuous_const
  · simpa [box] using h
  · exact fun _ hx _ he i => (he i).trans (hx i)
  intro x hx y hy i
  have h₁ := abs_le.mp (hx i)
  have h₂ := abs_le.mp (hy i)
  simp only
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

variable (P : Noise U)
include P

theorem neg {x : ι → ℝ} (hx : x∈U) : -x∈U :=
  P.solid _ hx _ (by intro i;simp)

theorem shared {x y z : ι → ℝ} (hx : x-z∈U) (hy : y-z∈U) : half x y∈U := by
  have hh := P.center _ hx _ (neg P hy)
  have he : half x y=fun i => ((x-z) i + (-(y-z)) i)/2 := by
    funext i;simp only [half,Pi.sub_apply,Pi.neg_apply];ring
  rwa [he]

theorem common {x y : ι → ℝ} (h : half x y∈U) :
    ∃ z, x-z∈U ∧ y-z∈U := by
  let z := fun i => (x i+y i)/2
  have h₁ : x-z=half x y := by funext i;simp only [z,half,Pi.sub_apply];ring
  have h₂ : y-z= -half x y := by funext i;simp only [z,half,Pi.sub_apply,Pi.neg_apply];ring
  exact ⟨z,h₁.symm ▸ h,h₂.symm ▸ neg P h⟩

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.box_noise
#print axioms Kasumi.Buried.Moment.Higher.neg
#print axioms Kasumi.Buried.Moment.Higher.shared
#print axioms Kasumi.Buried.Moment.Higher.common
