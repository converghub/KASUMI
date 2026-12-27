import InteriorRankSix
import InteriorRankInterior

/-! Exact premeasurement value for all six terms at once. Any subset of the ranks has its own attained maximum and minimum. All interior ranks suffice for equality with all raw observations. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

open Buried.Moment.Higher Buried.Moment.Higher.Optic BuriedFV
variable {A : Buried.Range} {J : List ℝ} {T : Train A}
variable (D : ℝ) (b₀ : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {S : Set (Fin (n+1))} {F G : Fin (n+1) → ℝ}

theorem raw_pair {Q : Set (Fin n)} (hq : Retains Q d) (he : Ambiguous Q d f g) :
    ∃ v, Covers d f v ∧ Covers d g v := by
  obtain ⟨hf,hg,hx,hy,hm,hw⟩ := pair_iff.mp he
  have hh := hq f g hf hg hx hy hm hw
  let V := fun i => (f i+g i)/2
  have hb : Boxed V := by
    intro i
    unfold V
    constructor <;> linarith only [(hx i).1,(hx i).2,(hy i).1,(hy i).2]
  refine ⟨V,⟨hx,hb,?_⟩,⟨hy,hb,?_⟩⟩
  all_goals
    intro i
    have ht := abs_le.mp (hh i)
    rw [abs_le]
    unfold V
    constructor <;> linarith only [ht.1,ht.2]

theorem raw_lower (ha : A.lo<A.hi) (hn : 1≤n) (hs : Schedule A J) (ht : Retains S d)
    (h : Lobe.solves D b₀ y₀ α L hL A n J d r) (he : Ambiguous S d F G) :
    halfGap (heat A J.sum) (F,G)≤r := by
  obtain ⟨V,h₁,h₂⟩ := raw_pair ht he
  obtain ⟨_,_,hx,hy,hm,_⟩ := pair_iff.mp he
  obtain ⟨Z,hZ⟩ := h
  have hh := same_information D b₀ y₀ α L hL (occurs A hx hy hm) hn
  have hu := (hZ _ (List.ofFn V) (train_count A hx)
    (by rw [train_units ha,normalized_covers];exact h₁)).shock
  have hv := (hZ _ (List.ofFn V) (train_count A hy)
    (by rw [train_units ha,normalized_covers];exact h₂)).shock
  simp only [exactTerms,actual_heat D b₀ y₀ α L hL A _ (allowed_time hs),hh,abs_le] at hu hv
  rw [halfGap,div_le_iff₀ (by norm_num : (0:ℝ)<2),abs_le]
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]

theorem ranked_iff (ha : A.lo<A.hi) (hn : 1≤n) (hs : Schedule A J) (hd : 0≤d) :
    WithRanks D b₀ y₀ α L hL A J S d r ↔ radius (heat A J.sum) S d≤r := by
  refine ⟨fun h => ?_,six_bound D b₀ y₀ α L hL ha hn hs hd⟩
  obtain ⟨F,G,he,hr⟩ := adverse (heat_continuous A J.sum _) S hd
  rw [←hr]
  exact ranked_lower D b₀ y₀ α L hL ha hn hs h he

theorem physical_iff (ha : A.lo<A.hi) (hn : 1≤n) (hs : Schedule A J) (hd : 0≤d)
    (ht : Retains S d) :
    Lobe.solves D b₀ y₀ α L hL A n J d r ↔ radius (heat A J.sum) S d≤r := by
  refine ⟨fun h => ?_,fun hr => from_ranks D b₀ y₀ α L hL (six_bound D b₀ y₀ α L hL ha hn hs hd hr)⟩
  obtain ⟨F,G,he,hr⟩ := adverse (heat_continuous A J.sum _) S hd
  rw [←hr]
  exact raw_lower D b₀ y₀ α L hL ha hn hs ht h he

theorem ranked_minimum (ha : A.lo<A.hi) (hn : 1≤n) (hs : Schedule A J)
    (hd : 0≤d) (S : Set (Fin (n+1))) :
    IsLeast {r | WithRanks D b₀ y₀ α L hL A J S d r} (radius (heat A J.sum) S d) :=
  ⟨(ranked_iff D b₀ y₀ α L hL ha hn hs hd).mpr le_rfl,
    fun _ h => (ranked_iff D b₀ y₀ α L hL ha hn hs hd).mp h⟩

theorem six_minimax (ha : A.lo<A.hi) (hn : 2≤n) (hs : Schedule A J) (hd : 0≤d) :
    ∃ F G : Fin (n+1) → ℝ, Ambiguous (middle (n+1)) d F G ∧
      (∃ v, Covers d F v ∧ Covers d G v) ∧
      halfGap (heat A J.sum) (F,G)=radius (heat A J.sum) (middle (n+1)) d ∧
      IsLeast {r | Lobe.solves D b₀ y₀ α L hL A n J d r} (halfGap (heat A J.sum) (F,G)) ∧
      IsLeast {r | WithRanks D b₀ y₀ α L hL A J (middle (n+1)) d r} (halfGap (heat A J.sum) (F,G)) := by
  have ht : Retains (middle (n+1)) d := all_widths (by omega) hd Subset.rfl
  have h₁ : 1≤n := by omega
  obtain ⟨F,G,he,hr⟩ := adverse (heat_continuous A J.sum _) (middle (n+1)) hd
  refine ⟨F,G,he,raw_pair ht he,hr,?_⟩
  rw [hr]
  exact ⟨⟨(physical_iff D b₀ y₀ α L hL ha h₁ hs hd ht).mpr le_rfl,
    fun _ h => (physical_iff D b₀ y₀ α L hL ha h₁ hs hd ht).mp h⟩,
    ranked_minimum D b₀ y₀ α L hL ha h₁ hs hd _⟩

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.raw_pair
#print axioms Kasumi.InteriorRank.raw_lower
#print axioms Kasumi.InteriorRank.ranked_iff
#print axioms Kasumi.InteriorRank.physical_iff
#print axioms Kasumi.InteriorRank.ranked_minimum
#print axioms Kasumi.InteriorRank.six_minimax
