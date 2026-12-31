import GeneralUniform

/-! A one-sided linear certificate with signed nuisance coordinates.
Row identities are only required on these coordinates. -/
noncomputable section
namespace Kasumi.General.Measurement
open Finset

variable {ι J : Type*} [Fintype ι] [Fintype J]

def dot {α : Type*} [Fintype α] (a b : α → ℝ) := ∑ i, a i * b i

def project (A : J → ι → ℝ) (x : ι → ℝ) : J → ℝ := fun j => dot (A j) x

structure Weights (J : Type*) where
  row : J → ℝ
  total : ℝ

def coefficient (A : J → ι → ℝ) (w : Weights J) (i : ι) :=
  (∑ j, w.row j * A j i) + w.total

def evaluation (w : Weights J) (y ε : J → ℝ) (t δ : ℝ) :=
  (∑ j, (w.row j * y j + |w.row j| * ε j)) + (w.total * t + |w.total| * δ)

def Majorizes (pos : ι → Prop) (A : J → ι → ℝ) (w : Weights J) (v : ι → ℝ) :=
  ∀ i, v i ≤ coefficient A w i ∧ (¬ pos i → v i = coefficient A w i)

theorem rearrange (A : J → ι → ℝ) (w : Weights J) (x : ι → ℝ) :
    dot (coefficient A w) x = dot w.row (project A x) + w.total * (∑ i, x i) := by
  simp only [dot, coefficient, project, add_mul, sum_mul, mul_sum, sum_add_distrib, mul_assoc]
  rw [sum_comm]

theorem scalar (a : ℝ) {x y r : ℝ} (h : |x-y| ≤ r) : a*x ≤ a*y + |a| * r := by
  have he := (le_abs_self (a*(x-y))).trans
    ((abs_mul a _).le.trans (mul_le_mul_of_nonneg_left h (abs_nonneg a)))
  linarith only [he]

theorem certificate {pos : ι → Prop} {A : J → ι → ℝ} {w : Weights J}
    {x v : ι → ℝ} {y ε : J → ℝ} {t δ : ℝ}
    (sig : ∀ i, pos i → 0 ≤ x i)
    (hy : ∀ j, |project A x j - y j| ≤ ε j)
    (ht : |(∑ i, x i) - t| ≤ δ)
    (hw : Majorizes pos A w v) :
    dot v x ≤ evaluation w y ε t δ := by
  have h : dot v x ≤ dot (coefficient A w) x := by
    apply Finset.sum_le_sum
    intro i _
    by_cases e : pos i
    · exact mul_le_mul_of_nonneg_right (hw i).1 (sig i e)
    · rw [(hw i).2 e]
  rw [rearrange] at h
  exact h.trans (add_le_add (sum_le_sum fun j _ => scalar _ (hy j)) (scalar _ ht))

variable [DecidableEq ι]
def select (i : ι) (s : ℝ) (k : ι) := if i = k then s else 0

theorem read_coordinate (x : ι → ℝ) (i : ι) (s : ℝ) :
    dot (select i s) x = s * x i := by
  simp [dot, select, ite_mul]

structure Dual (pos : ι → Prop) (A : J → ι → ℝ) where
  lower : ι → Weights J
  upper : ι → Weights J
  left : ∀ i, Majorizes pos A (lower i) (select i (-1))
  right : ∀ i, Majorizes pos A (upper i) (select i 1)

variable {pos : ι → Prop} {A : J → ι → ℝ} {x : ι → ℝ} {y ε : J → ℝ} {t δ : ℝ}

theorem bounds (d : Dual pos A) (sig : ∀ i, pos i → 0 ≤ x i)
    (hy : ∀ j, |project A x j - y j| ≤ ε j)
    (ht : |(∑ i, x i) - t| ≤ δ) (i : ι) :
    -evaluation (d.lower i) y ε t δ ≤ x i ∧ x i ≤ evaluation (d.upper i) y ε t δ := by
  have l := certificate sig hy ht (d.left i)
  have u := certificate sig hy ht (d.right i)
  rw [read_coordinate, neg_one_mul] at l
  rw [read_coordinate, one_mul] at u
  exact ⟨neg_le.mp l,u⟩

end Kasumi.General.Measurement
#print axioms Kasumi.General.Measurement.rearrange
#print axioms Kasumi.General.Measurement.scalar
#print axioms Kasumi.General.Measurement.certificate
#print axioms Kasumi.General.Measurement.read_coordinate
#print axioms Kasumi.General.Measurement.bounds
