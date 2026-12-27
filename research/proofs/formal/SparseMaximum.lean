import SparseActive

/-! Every maximizing pair obeys the active-count bound, including boundary or singular optima. A maximizer exists for every nonempty family with closed windows. -/
noncomputable section
namespace Kasumi.Buried.Moment.Sparse
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

variable {F G H J : ℝ → ℝ} {U : Finset ℝ} {R₀ R₁ : Finset ℕ} {c b₀ : ℕ → ℝ}

variable {o : ℝ} {I : Finset ℕ} {v : ℝ}

variable {r : Coords N}

variable {C : ℕ → Set ℝ}

def optimal (o : ℝ) (N : ℕ) (I : Finset ℕ) (C : ℕ → Set ℝ) (S T : Train a) :=
  fits o N I C S T ∧ ∀ A B : Train a, fits o N I C A B →
    inverse A-inverse B ≤ inverse S-inverse T

theorem optimum_size (hx₀ : o≤a.lo) (ho : optimal o N I C S T) : small (active o I C S T).card S T := by
  obtain ⟨r,hs,ht⟩ := as_coordinates S T ho.1.1 ho.1.2.1
  refine necessary hx₀ hs ht ((feasible_iff_rows hs ht).mpr ho.1) ?_
  intro y hy
  change weighted signs invPressure y ≤ weighted signs invPressure r
  rw [signed_sum,signed_sum,hs,ht]
  exact ho.2 (from_row y hy.1 true) (from_row y hy.1 false)
    ((feasible_iff_rows (r:=y) rfl rfl).mp hy)

theorem exists_optimum (hx₀ : o≤a.lo) (hc : ∀ i∈I, IsClosed (C i)) (h : fits o N I C S T) :
    ∃ A B : Train a, optimal o N I C A B ∧ small (active o I C A B).card A B := by
  obtain ⟨r,hs,ht⟩ := as_coordinates S T h.1 h.2.1
  have hr := (feasible_iff_rows hs ht).mpr h
  obtain ⟨x,hx,hm⟩ := (compact_domain' (o:=o) a N hc).exists_isMaxOn ⟨r,hr⟩
    ((continuous_objective a signs 0).mono (fun _ hx => hx.1))
  let A := from_row x hx.1 true
  let B := from_row x hx.1 false
  refine ⟨A,B,⟨(feasible_iff_rows (r:=x) rfl rfl).mp hx,?_⟩,necessary hx₀ rfl rfl hx hm⟩
  intro R W hw
  obtain ⟨u,hu,hv⟩ := as_coordinates R W hw.1 hw.2.1
  have he := hm ((feasible_iff_rows hu hv).mpr hw)
  change weighted signs invPressure u ≤ weighted signs invPressure x at he
  rw [signed_sum,signed_sum,hu,hv] at he
  exact he

end Kasumi.Buried.Moment.Sparse
#print axioms Kasumi.Buried.Moment.Sparse.optimum_size
#print axioms Kasumi.Buried.Moment.Sparse.exists_optimum
