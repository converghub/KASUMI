import InteriorRankMinimal

/-! Minimum number of fixed retained ranks and uniqueness of the smallest subset. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

theorem middle_card (n : ℕ) : (middle n).ncard=n-2 := by
  apply Set.ncard_eq_of_bijective (fun i hi => (⟨i+1,by omega⟩ : Fin n))
  · intro i hi
    have ⟨h₁,h₂⟩ := hi
    exact ⟨i.val-1,by omega,Fin.ext (by simp only [Nat.sub_add_cancel h₁])⟩
  · intro i hi
    exact ⟨Nat.succ_pos _,by dsimp;omega⟩
  intro i j _ _ he
  exact Nat.succ.inj (congrArg Fin.val he)

theorem count_unique {S : Set (Fin n)} (hs : middle n⊆S) :
    n-2≤S.ncard ∧ (S.ncard=n-2 ↔ S=middle n) := by
  refine ⟨(middle_card n).symm.trans_le (Set.ncard_le_ncard hs),?_,?_⟩
  · intro he
    by_contra hn
    have hl := Set.ncard_lt_ncard (show middle n⊂S from ⟨hs,fun h => hn (Subset.antisymm h hs)⟩)
    rw [middle_card,he] at hl
    exact (lt_irrefl _ hl)
  rintro rfl
  exact middle_card _

theorem rank_minimum (hn : 3≤n) :
    IsLeast {k | ∃ S : Set (Fin n), (∀ d : ℝ, 0≤d → Retains S d) ∧ S.ncard=k} (n-2) := by
  refine ⟨⟨middle n,(uniform_exact hn).mpr Subset.rfl,middle_card n⟩,?_⟩
  rintro k ⟨S,hS,rfl⟩
  exact (count_unique ((uniform_exact hn).mp hS)).1

theorem small_minimum (hn : 3≤n) :
    ∃ D : ℝ, 0<D ∧ ∀ d∈Ioc (0:ℝ) D,
      IsLeast {k | ∃ S : Set (Fin n), Retains S d ∧ S.ncard=k} (n-2) ∧
      ∀ S : Set (Fin n), Retains S d → (S.ncard=n-2 ↔ S=middle n) := by
  obtain ⟨D,hD,h⟩ := small_exact hn
  refine ⟨D,hD,fun d hd => ⟨⟨⟨middle n,(h d hd _).mpr Subset.rfl,middle_card n⟩,?_⟩,
    fun S hS => (count_unique ((h d hd S).mp hS)).2⟩⟩
  rintro k ⟨S,hS,rfl⟩
  exact (count_unique ((h d hd S).mp hS)).1

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.middle_card
#print axioms Kasumi.InteriorRank.count_unique
#print axioms Kasumi.InteriorRank.rank_minimum
#print axioms Kasumi.InteriorRank.small_minimum
