import GeneralDual
import GeneralConservative

/-! Arbitrary families of experiments, including different partitions,
surface parameter spaces, numbers of constituents and test functions. -/
noncomputable section
namespace Kasumi.General
open Coupled Recovery Measurement

variable {D Y : Type*} {C E I : D → Type*} [∀ x, Fintype (C x)]
  [∀ x, MeasurableSpace (E x)] [∀ x, Fintype (I x)]
  (p : ∀ x, Flow (C x) (E x) (I x)) (φ : D → Scalar) (d : D → Readouts)
  (ok : D → Y → Prop) (t : Y → ℝ) (r b : Fin 8 → ℝ) (δ : ℝ)

def target (x : D) := (p x).eight (φ x) (d x)
def observable (x : D) := (d x).stopped + (p x).outflow (φ x) - (p x).reversible (φ x)

structure Experiments : Prop where
  solution : ∀ x, Solution (p x)
  test : ∀ x, Test (p x).geo.zone (φ x)
  finite : ∀ x, FiniteHeat (p x) (φ x)
  positive : ∀ x z, 0 ≤ φ x z

theorem readings (h : Experiments p φ) (x : D) :
    (∑ i, target p φ d x i) = observable p φ d x ∧
      ∀ i, physical i → 0 ≤ target p φ d x i :=
  ⟨eight_balance (h.solution x) (h.test x) (h.finite x) (d x),
   physical_sign (h.solution x) (h.positive x) (d x)⟩

/-- Sharp for this particular family and this particular observation relation. -/
theorem separation_iff (h : Experiments p φ) :
    Guarded ok (target p φ d) t physical b ↔
    (∀ x z y, ok x y → ok z y → ∀ i, |target p φ d x i - target p φ d z i| ≤ 2 * b i) ∧
    ∀ y (xs : Fin 8 → D), (∀ i, ok (xs i) y) →
       (∑ i, clipped physical (target p φ d (xs i)) b i) ≤ t y ∧
       t y ≤ ∑ i, (target p φ d (xs i) i + b i) :=
  guarded_iff _ _ _ _ _ (fun x _ _ => (readings p φ d h x).2)

theorem protect_experiments (h : Experiments p φ) (hr : ∀ i, 0 ≤ r i)
    (he : ∀ x y, ok x y → |observable p φ d x - t y| ≤ δ)
    (hd : ∀ x z y, ok x y → ok z y → ∀ i, |target p φ d x i - target p φ d z i| ≤ 2 * r i)
    (budget : Sweep physical r b δ) :
    Guarded ok (target p φ d) t physical b := by
  apply noisy_protect _ _ _ _ r _ δ _ _ hd has_signed
    ((sweep_iff _ _ _ _ hr (Or.inr has_signed)).mp budget)
  · intro x y hx
    rw [(readings p φ d h x).1]
    exact he _ _ hx
  · exact fun x _ _ => (readings p φ d h x).2

variable {J : Type*} [Fintype J]
  (A : Y → J → Fin 8 → ℝ) (y ε : Y → J → ℝ)

/-- Verification uses only sensor rows, a measured balance, the prescribed
tolerances and the signed multipliers. No state reconstruction is required. -/
theorem measured (h : Experiments p φ) (hr : ∀ i, 0 ≤ r i)
    (he : ∀ x z, ok x z → |observable p φ d x - t z| ≤ δ)
    (hy : ∀ x z, ok x z → ∀ j, |project (A z) (target p φ d x) j - y z j| ≤ ε z j)
    (w : ∀ z, Dual physical (A z))
    (width : ∀ z, (∃ x, ok x z) → ∀ i,
      evaluation ((w z).upper i) (y z) (ε z) (t z) δ +
      evaluation ((w z).lower i) (y z) (ε z) (t z) δ ≤ 2 * r i)
    (budget : Sweep physical r b δ) :
    Guarded ok (target p φ d) t physical b := by
  apply protect_experiments p φ d ok t r b δ h hr he _ budget
  intro x x' z hx hx' i
  have bound (u : D) (hu : ok u z) := bounds (t := t z) (δ := δ) (w z) (readings p φ d h u).2
    (hy u z hu) (by rw [(readings p φ d h u).1]; exact he u z hu) i
  obtain ⟨l,r₁⟩ := bound x hx
  obtain ⟨l',r₂⟩ := bound x' hx'
  have c := width z ⟨x,hx⟩ i
  rw [abs_le]
  constructor <;> linarith only [l,r₁,l',r₂,c]

end Kasumi.General
#print axioms Kasumi.General.readings
#print axioms Kasumi.General.separation_iff
#print axioms Kasumi.General.protect_experiments
#print axioms Kasumi.General.measured
