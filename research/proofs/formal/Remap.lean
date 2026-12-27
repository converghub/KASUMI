import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Implicit upwind remapping on a closed finite set of cells.

The nonnegative swept volume a i j travels from i to j. The pressure
stage leaves volume W i in cell i. The final grid volume is V i.
An arbitrary conserved density x is remapped to y. The same mixing
coefficients work for every component of a vector of conserved densities.
-/

noncomputable section
namespace Kasumi.Remap
open Finset

structure Grid (ι : Type*) [Fintype ι] where
  V : ι → ℝ
  W : ι → ℝ
  a : ι → ι → ℝ
  volume : ∀ i, 0 < V i
  stage : ∀ i, 0 < W i
  swept : ∀ i j, 0 ≤ a i j
  balance : ∀ i, W i = V i + ∑ j, (a i j - a j i)

variable {ι : Type*} [Fintype ι] (G : Grid ι)
variable {x y : ι → ℝ}

def op : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun y i := (G.V i + ∑ j, G.a i j) * y i - ∑ j, G.a j i * y j
  map_add' y z := by
    funext i
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c y := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sub, mul_sum]
    rw [mul_left_comm, show (∑ j, G.a j i * (c * y j)) =
        ∑ j, c * (G.a j i * y j) from sum_congr rfl fun _ _ => mul_left_comm _ _ _]

def Solves (x y : ι → ℝ) : Prop :=
  ∀ i, (G.V i + ∑ j, G.a i j) * y i - ∑ j, G.a j i * y j = G.W i * x i

theorem op_apply (y : ι → ℝ) (i : ι) :
    op G y i = (G.V i + ∑ j, G.a i j) * y i - ∑ j, G.a j i * y j := rfl

theorem solves_iff : Solves G x y ↔ op G y = fun i => G.W i * x i :=
  ⟨fun h => funext h, fun h i => congrFun h i⟩

/-- The row sum of the implicit system is the positive stage volume. -/
theorem rows (i : ι) :
    G.V i + ∑ j, G.a i j = G.W i + ∑ j, G.a j i := by
  rw [G.balance, sum_sub_distrib]
  ring

theorem min_bound (y : ι → ℝ) (i : ι) (h : ∀ j, y i ≤ y j) :
    op G y i ≤ G.W i * y i := by
  have hh : (∑ j, G.a j i) * y i ≤ ∑ j, G.a j i * y j := by
    rw [sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (G.swept j i)
  rw [op_apply, rows, add_mul]
  linarith only [hh]

theorem inverse_nonnegative (hy : ∀ i, 0 ≤ op G y i) (i : ι) : 0 ≤ y i := by
  obtain ⟨j, _, hj⟩ := univ.exists_min_image y ⟨i, mem_univ _⟩
  have h := (hy j).trans (min_bound G y j fun k => hj k (mem_univ _))
  exact (nonneg_of_mul_nonneg_right h (G.stage j)).trans (hj i (mem_univ _))

theorem injective : Function.Injective (op G) := by
  intro y z h
  funext i
  have h₁ := inverse_nonnegative G (y := y - z) (by rw [map_sub, h, sub_self]; exact fun _ => le_rfl) i
  have h₂ := inverse_nonnegative G (y := z - y) (by rw [map_sub, h, sub_self]; exact fun _ => le_rfl) i
  exact le_antisymm (sub_nonneg.mp h₂) (sub_nonneg.mp h₁)

theorem unique (x : ι → ℝ) : ∃! y, Solves G x y := by
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective (injective G) (fun i => G.W i * x i)
  exact ⟨y, (solves_iff G).mpr hy, fun z hz =>
    injective G (((solves_iff G).mp hz).trans hy.symm)⟩

theorem nonnegative (h : Solves G x y) (hx : ∀ i, 0 ≤ x i) (i : ι) :
    0 ≤ y i := by
  refine inverse_nonnegative G (fun j => ?_) i
  rw [op_apply, h j]
  exact mul_nonneg (G.stage j).le (hx j)

theorem positive (h : Solves G x y) (hx : ∀ i, 0 < x i) (i : ι) :
    0 < y i := by
  obtain ⟨j, _, hj⟩ := univ.exists_min_image y ⟨i, mem_univ _⟩
  have hm := min_bound G y j fun k => hj k (mem_univ _)
  rw [op_apply, h j] at hm
  exact (hx j).trans_le ((le_of_mul_le_mul_left hm (G.stage j)).trans (hj i (mem_univ _)))

theorem conservation (h : Solves G x y) :
    ∑ i, G.V i * y i = ∑ i, G.W i * x i := by
  have he := sum_congr (s₁ := univ) rfl fun i _ => h i
  simp only [add_mul, sum_mul, sum_sub_distrib, sum_add_distrib] at he
  rw [sum_comm (f := fun i j => G.a j i * y j), add_sub_cancel_right] at he
  exact he

/-- A single row-stochastic matrix remaps every component. Its columns
transport the stage volume weights to the final volume weights. -/
theorem mixing :
    ∃ b : ι → ι → ℝ,
      (∀ i j, 0 ≤ b i j) ∧
      (∀ i, ∑ j, b i j = 1) ∧
      (∀ j, ∑ i, G.V i * b i j = G.W j) ∧
      (∀ x y, Solves G x y ↔ ∀ i, y i = ∑ j, b i j * x j) := by
  classical
  let e : ι → ι → ℝ := fun j i => if i = j then 1 else 0
  choose col hc using fun j => (unique G (e j)).exists
  have expansion (x : ι → ℝ) : Solves G x (∑ j, x j • col j) := by
    rw [solves_iff, map_sum]
    funext i
    have hp (j : ι) := (solves_iff G).mp (hc j)
    simp only [sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hp]
    simp [e, mul_ite, mul_comm]
  have rep (x y : ι → ℝ) : Solves G x y ↔ ∀ i, y i = ∑ j, col j i * x j := by
    have aux : Solves G x (fun i => ∑ j, col j i * x j) := by
      convert expansion x using 1
      funext i
      simp only [sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    exact ⟨fun hy => congrFun ((unique G x).unique hy aux), fun h => (funext h).symm ▸ aux⟩
  refine ⟨fun i j => col j i, fun i j => nonnegative G (hc j)
    (fun k => by unfold e; split <;> simp) i, ?_, ?_, rep⟩
  · have ho : Solves G (fun _ => 1) (fun _ => 1) := by
      intro i
      simp only [mul_one, rows G i, add_sub_cancel_right]
    intro i
    simpa using ((rep _ _).mp ho i).symm
  intro j
  simpa [e, mul_ite] using conservation G (hc j)

end Kasumi.Remap

#print axioms Kasumi.Remap.op_apply
#print axioms Kasumi.Remap.solves_iff
#print axioms Kasumi.Remap.rows
#print axioms Kasumi.Remap.min_bound
#print axioms Kasumi.Remap.inverse_nonnegative
#print axioms Kasumi.Remap.injective
#print axioms Kasumi.Remap.unique
#print axioms Kasumi.Remap.nonnegative
#print axioms Kasumi.Remap.positive
#print axioms Kasumi.Remap.conservation
#print axioms Kasumi.Remap.mixing
