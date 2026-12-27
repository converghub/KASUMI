import SparseRegion

/-! Interior channels are inactive locally. Only sensors exactly on a window boundary count toward the pressure support. -/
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

theorem idle (hs : row r true=S.points) (ht : row r false=T.points) (C : ℕ → Set ℝ)
    (I : Finset ℕ) : ∀ᶠ y in 𝓝 r, ∀ i : ↥I,
      i.val ∉ active o I C S T → freq o i.val (keep a r y) ∈ C i.val := by
  classical
  rw [Filter.eventually_all]
  intro i
  by_cases hi : i.val ∈ active o I C S T
  · exact Eventually.of_forall fun _ h => (h hi).elim
  have h' : contrast o (i.val+1) S T ∈ interior (C i.val) := by
    by_contra h
    exact hi (Finset.mem_filter.mpr ⟨i.property,h⟩)
  have hv : C i.val ∈ 𝓝 ((freq o i.val ∘ keep a r) r) := by
    rw [Function.comp_apply,Stationary.fix,eval_freq hs ht]
    exact mem_interior_iff_mem_nhds.mp h'
  have hw : ContinuousAt (freq o i.val ∘ keep a r) r :=
    (continuous_freq (o:=o) N i).continuousAt.comp (continuousAt_pi.mpr
      fun j => (keep_strict a r j).hasFDerivAt.continuousAt)
  have hy : ∀ᶠ y in 𝓝 r, freq o i.val (keep a r y) ∈ C i.val := hw.preimage_mem_nhds hv
  exact hy.mono (fun _ h _ => h)

theorem necessary (ho : o≤a.lo) (hs : row r true=S.points) (ht : row r false=T.points)
    (hr : r∈domain o a N I C)
    (hmax : IsMaxOn (weighted signs invPressure) (domain o a N I C) r) :
    small (active o I C S T).card S T := by
  classical
  apply support ho hr.1.1 hs ht
  apply Or.inr
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [nearby a r hr.1.1,idle (o:=o) hs ht C I] with y hy hh he
  simp only [Set.mem_setOf_eq,Function.comp_apply,Stationary.fix] at he ⊢
  apply hmax
  refine ⟨⟨hy,fun k => Fin.elim0 k⟩,?_⟩
  intro i
  by_cases hi : i.val ∈ active o I C S T
  · rw [show freq o i.val (keep a r y)=freq o i.val r from he ⟨i.val,hi⟩]
    exact hr.2 i
  exact hh i hi

end Kasumi.Buried.Moment.Sparse
#print axioms Kasumi.Buried.Moment.Sparse.idle
#print axioms Kasumi.Buried.Moment.Sparse.necessary
