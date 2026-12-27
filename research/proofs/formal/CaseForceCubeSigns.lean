import CaseForceCubeForce

/-! A count over actual real-valued nearest fields. The uniform ties-away
rule is the unique minimum of the absolute x-force error in this family. -/
noncomputable section
namespace Kasumi.CaseForce.Cube
open Kasumi.PressureWork

attribute [local irreducible] positiveCode anchor score

theorem other_gap {s : Code} (hs : s ≠ awayCode) :
    if positiveCode s then (5000000000:ℝ) < ticks * drag (field s)
    else (ticks:ℝ) * drag (field s) < -5000000000 := by
  have h := (every_eq _).mp score_tests.1 s
  rw [separated,if_neg hs] at h
  obtain ⟨hl,hu⟩ := abs_lt.mp (drag_bound s)
  by_cases hp : positiveCode s = true
  · rw [if_pos hp] at h ⊢
    have a : (5000000004:ℝ) < mark cube s := by
      rw [mark,lt_div_iff₀ denom_pos]
      exact_mod_cast of_decide_eq_true h
    linarith only [hl,a]
  · rw [if_neg hp] at h ⊢
    have a : mark cube s < (-5000000004:ℝ) := by
      rw [mark,div_lt_iff₀ denom_pos]
      exact_mod_cast of_decide_eq_true h
    linarith only [hu,a]

theorem flag_iff (s : Code) :
    (positiveCode s = true ↔ 0 < drag (field s)) ∧
    (positiveCode s ≠ true ↔ drag (field s) < 0) := by
  by_cases hs : s = awayCode
  · subst s
    have h := (every_eq _).mp score_tests.1 awayCode
    rw [separated,if_pos rfl] at h
    exact ⟨iff_of_true h policy_signs.2,
      iff_of_false (not_not.mpr h) (not_lt.mpr policy_signs.2.le)⟩
  have h := other_gap hs
  by_cases hp : positiveCode s = true
  · rw [if_pos hp] at h
    have k := pos_if ((by norm_num : (0:ℝ) < 5000000000).trans h)
    exact ⟨iff_of_true hp k,iff_of_false (not_not.mpr hp) (not_lt.mpr k.le)⟩
  · rw [if_neg hp] at h
    have k := neg_if (h.trans (by norm_num))
    exact ⟨iff_of_false hp (not_lt.mpr k.le),iff_of_true hp k⟩

theorem positive_count : Fintype.card {s : Code // positiveCode s = true} = 44 := by
  have h := score_tests.2
  rw [List.countP_eq_length_filter,
    ←List.toFinset_card_of_nodup ((List.nodup_finRange 128).filter positiveCode),
    List.toFinset_filter,List.toFinset_finRange] at h
  rw [Fintype.card_subtype]
  exact h

theorem field_count (p : Code → Prop) (q : Vec Edge → Prop)
    (h : ∀ s, p s ↔ q (field s)) :
    Nat.card {u : Vec Edge // Rounded u ∧ q u} = Nat.card {s : Code // p s} := by
  let f : {s : Code // p s} → {u : Vec Edge // Rounded u ∧ q u} :=
    fun s => ⟨field s.val,fields_nearest _,(h _).mp s.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro s t he
      exact Subtype.ext (fields_injective (congrArg Subtype.val he))
    · rintro ⟨u,hu,hq⟩
      obtain ⟨s,rfl⟩ := fields_cover u hu
      exact ⟨⟨s,(h s).mpr hq⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

theorem sign_counts :
    Nat.card {u : Vec Edge // Rounded u ∧ 0 < drag u} = 44 ∧
    Nat.card {u : Vec Edge // Rounded u ∧ drag u < 0} = 84 := by
  constructor
  · rw [field_count (fun s => positiveCode s = true) (fun u => 0 < drag u)
      (fun s => (flag_iff s).1),Nat.card_eq_fintype_card,positive_count]
  · rw [field_count (fun s => ¬ positiveCode s = true) (fun u => drag u < 0)
      (fun s => (flag_iff s).2),Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl (fun s => positiveCode s = true),positive_count,Fintype.card_fin]

theorem away_gap (u : Vec Edge) (hu : Rounded u) (hn : u ≠ field awayCode) :
    19 * |drag (field awayCode)| < |drag u| := by
  obtain ⟨s,rfl⟩ := fields_cover u hu
  have h := other_gap (s:=s) (fun he => hn (congrArg field he))
  have hl : (5000000000:ℝ) < |(ticks:ℝ) * drag (field s)| := by
    by_cases hp : positiveCode s = true
    · rw [if_pos hp] at h
      exact h.trans_le (le_abs_self _)
    rw [if_neg hp] at h
    exact (lt_neg.mp h).trans_le (neg_le_abs _)
  rw [abs_mul,abs_of_pos ticks_pos] at hl
  rw [abs_of_pos policy_signs.2]
  apply lt_of_mul_lt_mul_left _ ticks_pos.le
  linarith only [hl,policy_bands.2.2.2]

theorem unique_best (u : Vec Edge) (hu : Rounded u) :
    |drag u| ≤ |drag (field awayCode)| ↔ u = field awayCode := by
  constructor
  · intro h
    by_contra hn
    linarith only [away_gap u hu hn,h,abs_nonneg (drag (field awayCode))]
  · rintro rfl
    exact le_rfl

end Kasumi.CaseForce.Cube

#print axioms Kasumi.CaseForce.Cube.other_gap
#print axioms Kasumi.CaseForce.Cube.flag_iff
#print axioms Kasumi.CaseForce.Cube.positive_count
#print axioms Kasumi.CaseForce.Cube.field_count
#print axioms Kasumi.CaseForce.Cube.sign_counts
#print axioms Kasumi.CaseForce.Cube.away_gap
#print axioms Kasumi.CaseForce.Cube.unique_best
