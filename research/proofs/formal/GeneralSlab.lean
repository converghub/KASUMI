import GeneralSlabCenter

/-! The smallest common tolerance for one consistent report is the
maximum of the coordinate, upper-sum and lower-sum bounds. For the
lower sum it suffices to include the ties of each superlevel together. -/
noncomputable section
namespace Kasumi.General.Recovery.Slab
open scoped Classical
open Finset

variable {ι : Type*} [Fintype ι]

def Outside (pos : ι → Prop) (s : Finset ι) := ∀ i, i ∉ s → pos i

def level (pos : ι → Prop) (v : ι → ℝ) (z : ℝ) :=
  univ.filter (fun i => ¬pos i ∨ z ≤ v i)

def Common (family : Finset ι → Prop) (l u : ι → ℝ) (T b : ℝ) :=
  (∀ i, (u i - l i) / 2 ≤ b) ∧
  (T - ∑ i, l i) / Fintype.card ι ≤ b ∧
  ∀ s, family s → ((∑ i ∈ s, u i) - T) / s.card ≤ b

variable {lo hi : ι → ℝ} {T δ : ℝ} {pos : ι → Prop}

omit [Fintype ι] in
theorem entry_test (pos : ι → Prop) (l u : ι → ℝ) (i : ι) (b : ℝ)
    (sign : pos i → 0 ≤ l i) (bound : l i ≤ u i) :
    clipped pos u (fun _ => b) i ≤ l i + b ↔ (u i - l i) / 2 ≤ b := by
  have eq : u i - b ≤ l i + b ↔ (u i - l i) / 2 ≤ b := by
    constructor <;> intro h <;> linarith only [h]
  by_cases hp : pos i
  · simp only [clipped, if_pos hp, max_le_iff, eq]
    exact and_iff_right_of_imp fun h => by linarith only [sign hp, bound, h]
  simp only [clipped, if_neg hp, eq]

theorem subset_bound (v : ι → ℝ) (b : ℝ) {s : Finset ι} (h : Outside pos s) :
    (∑ i ∈ s, v i) - s.card * b ≤ ∑ i, clipped pos v (fun _ => b) i := by
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  have hl : (∑ i ∈ s, (v i - b)) ≤ ∑ i ∈ s, clipped pos v (fun _ => b) i := by
    refine sum_le_sum fun i _ => ?_
    unfold clipped
    split
    · exact le_max_right _ _
    exact le_rfl
  apply hl.trans
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro i _ hi
  simp only [clipped, if_pos (h i hi)]
  exact le_max_left _ _

theorem level_outside (pos : ι → Prop) (v : ι → ℝ) (z : ℝ) : Outside pos (level pos v z) := by
  intro i hi
  by_contra hn
  exact hi (mem_filter.mpr ⟨mem_univ _, Or.inl hn⟩)

theorem level_value (pos : ι → Prop) (v : ι → ℝ) (b : ℝ) :
    ∑ i, clipped pos v (fun _ => b) i =
    (∑ i ∈ level pos v b, v i) - (level pos v b).card * b := by
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, level, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hp : pos i
  · by_cases hb : b ≤ v i
    · simp [clipped, hp, hb, max_eq_right (sub_nonneg.mpr hb)]
    · simp [clipped, hp, hb, max_eq_left (sub_nonpos.mpr (le_of_not_ge hb))]
  simp [clipped,hp]

omit [Fintype ι] in
theorem outside_pos (free : ∃ j, ¬pos j) {s : Finset ι} (h : Outside pos s) :
    0 < (s.card : ℝ) := by
  obtain ⟨j,hj⟩ := free
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨j,by_contra fun hn => hj (h _ hn)⟩)

/-- A sorted prefix scan may use any order among tied guarded entries.
Only the prefixes after each whole block of ties are needed. -/
theorem scan_iff (hc : Consistent lo hi T δ) (sign : ∀ i, pos i → 0 ≤ lo i)
    (free : ∃ j, ¬pos j) (family : Finset ι → Prop)
    (valid : ∀ s, family s → Outside pos s)
    (cover : ∀ z, family (level pos (high lo hi T δ) z)) (b : ℝ) :
    Recover pos lo hi T δ (fun _ => b) ↔ Common family (low lo hi T δ) (high lo hi T δ) T b := by
  haveI : Nonempty ι := ⟨free.choose⟩
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have key (i : ι) := entry_test pos (low lo hi T δ) (high lo hi T δ) i b
    (fun hi' => (sign i hi').trans (le_max_left _ _)) (width hc i)
  rw [reconstruct_iff hc]
  dsimp only [Common]
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, div_le_iff₀ hn]
  constructor
  · rintro ⟨pairs, hl, hu⟩
    refine ⟨fun i => (key i).mp (pairs i), ?_, ?_⟩
    · linarith only [hu]
    intro s hs
    have out := valid s hs
    rw [div_le_iff₀ (outside_pos free out)]
    linarith only [(subset_bound (high lo hi T δ) b out).trans hl]
  rintro ⟨pairs, hu, hl⟩
  refine ⟨fun i => (key i).mpr (pairs i), ?_, by linarith only [hu]⟩
  have bound := (div_le_iff₀ (outside_pos free (valid _ (cover b)))).mp (hl _ (cover b))
  rw [level_value]
  linarith only [bound]

theorem sharp_iff (hc : Consistent lo hi T δ) (sign : ∀ i, pos i → 0 ≤ lo i)
    (free : ∃ j, ¬pos j) (b : ℝ) :
    Recover pos lo hi T δ (fun _ => b) ↔
      Common (Outside pos) (low lo hi T δ) (high lo hi T δ) T b :=
  scan_iff hc sign free _ (fun _ h => h) (level_outside pos _) b

end Kasumi.General.Recovery.Slab
#print axioms Kasumi.General.Recovery.Slab.entry_test
#print axioms Kasumi.General.Recovery.Slab.subset_bound
#print axioms Kasumi.General.Recovery.Slab.level_outside
#print axioms Kasumi.General.Recovery.Slab.level_value
#print axioms Kasumi.General.Recovery.Slab.outside_pos
#print axioms Kasumi.General.Recovery.Slab.scan_iff
#print axioms Kasumi.General.Recovery.Slab.sharp_iff
