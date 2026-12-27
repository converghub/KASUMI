import InteriorRankPrice
import InteriorRankCounter
import InteriorRankThree

/-! Exact rational sorting and a sufficient choice of retained ranks. Only the fixed positive-width interior choice is asserted uniformly minimal. For dimensions greater than three an intermediate width may permit additional omissions. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

def keep (n : ℕ) (q : ℚ) (i : Fin n) : Bool :=
  if 1/2≤q ∨ (n=3 ∧ 1/4≤q) then false
  else if q=0 then decide (i.val=0)
  else decide (0 < i.val ∧ i.val+1 < n)

def chosen (n : ℕ) (q : ℚ) := { i : Fin n | keep n q i=true }

def read (q : ℚ) (v : Fin n → ℚ) (i : Fin n) : Option ℚ :=
  if keep n q i then some (ordered v i) else none

theorem sufficient (hn : 3≤n) {q : ℚ} (hq : 0≤q) : Retains (chosen n q) (q:ℝ) := by
  by_cases hh : 1/2≤q
  · exact wide _ (by simpa using (Rat.cast_le (K:=ℝ)).mpr hh)
  by_cases hz : q=0
  · subst q
    rw [Rat.cast_zero]
    apply zero_width
    refine ⟨first hn,?_⟩
    norm_num [chosen,keep,first]
  by_cases hu : n=3 ∧ 1/4≤q
  · obtain ⟨rfl,ht⟩ := hu
    have hp := hq.lt_of_ne (Ne.symm hz)
    exact (three_exact (Rat.cast_pos.mpr hp)).mpr (.inr (by simpa using (Rat.cast_le (K:=ℝ)).mpr ht))
  apply all_widths hn (Rat.cast_nonneg.mpr hq)
  intro i hi
  have he : ¬(1/2≤q ∨ n=3 ∧ 1/4≤q) := not_or.mpr ⟨hh,hu⟩
  simp only [chosen,Set.mem_setOf_eq,keep,if_neg he,if_neg hz,decide_eq_true_eq]
  exact hi

theorem sort_real (v : Fin n → ℚ) : ordered (castRow v)=castRow (ordered v) := by
  apply ordered_unique
  · exact fun _ _ h => Rat.cast_le.mpr (ordered_mono v h)
  have hp := (ordered_list v).map (fun x : ℚ => (x:ℝ))
  rwa [List.map_ofFn,List.map_ofFn] at hp

theorem read_exact (v : Fin n → ℚ) (q : ℚ) (i : Fin n) :
    (read q v i).map (fun x : ℚ => (x:ℝ))=
    if keep n q i then some (ordered (castRow v) i) else none := by
  rw [read,sort_real]
  split <;> rfl

theorem read_valid {v : Fin n → ℚ} {q : ℚ} (h : Covers (q:ℝ) f (castRow v)) :
    Reports (q:ℝ) f (fun i : chosen n q => ((ordered v i.val : ℚ):ℝ)) := by
  have hv := measured_ranks (chosen n q) h
  rw [sort_real] at hv
  exact hv

theorem read_omission {v : Fin n → ℚ} {q : ℚ} (i : Fin n) :
    read q v i=none ↔ i∉chosen n q := by
  simp [read,chosen]

theorem read_six {A : Buried.Range} {J : List ℝ}
    (D : ℝ) (b₀ : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
    (ha : A.lo<A.hi) (hn : 2≤n) (hs : BuriedFV.Schedule A J) {q : ℚ} (hq : 0≤q) :
    Buried.Moment.Higher.Optic.Lobe.solves D b₀ y₀ α L hL A n J (q:ℝ) r ↔
      WithRanks D b₀ y₀ α L hL A J (chosen (n+1) q) (q:ℝ) r :=
  (physical_iff D b₀ y₀ α L hL ha (by omega) hs (Rat.cast_nonneg.mpr hq)
    (sufficient (by omega) hq)).trans
    (ranked_iff D b₀ y₀ α L hL ha (by omega) hs (Rat.cast_nonneg.mpr hq)).symm

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.sufficient
#print axioms Kasumi.InteriorRank.sort_real
#print axioms Kasumi.InteriorRank.read_exact
#print axioms Kasumi.InteriorRank.read_valid
#print axioms Kasumi.InteriorRank.read_omission
#print axioms Kasumi.InteriorRank.read_six
