import MedianHeatBracket

/-! The comparison terminates even at equality. A rational stationary-root test handles equality first. Else subdivision eventually gives a strict sign. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
variable {C Q W E Z A H T : ℚ}

def resolved (C Q E : ℚ) (j : ℕ) :=
  let I := bounds C Q j
  decide (I.2<E ∨ E<I.1)

theorem resolution (hc : 0<(C:ℝ)) (hq : (Q:ℝ)∈Icc (0:ℝ) (1/2))
    (h : ¬exactHit C Q E=true) : ∃ j, resolved C Q E j=true := by
  have hv := (hit_iff hc hq).not.mp h
  have hp := abs_pos.mpr (sub_ne_zero.mpr hv)
  have hk := kernel_pos hc hc (le_refl (0:ℝ))
  obtain ⟨j,hj⟩ := fine (div_pos hp (mul_pos (by norm_num : (0:ℝ)<2) hk))
  rw [le_div_iff₀ (by positivity)] at hj
  obtain ⟨hl,hr,hs⟩ := certified hc hq j
  refine ⟨j,?_⟩
  dsimp only [resolved]
  rw [decide_eq_true_eq,←Rat.cast_lt (K:=ℝ),←Rat.cast_lt (K:=ℝ)]
  rcases lt_or_gt_of_ne hv with he|he
  · rw [abs_of_neg (sub_neg.mpr he)] at hj
    exact Or.inl (by linarith only [hj,he,hs,hl])
  rw [abs_of_pos (sub_pos.mpr he)] at hj
  exact Or.inr (by linarith only [hj,he,hs,hr])

def result (C Q E : ℚ) (hc : 0<(C:ℝ)) (hq : (Q:ℝ)∈Icc (0:ℝ) (1/2)) : Ordering :=
  if hh : exactHit C Q E=true then .eq
  else
    let j := Nat.find (resolution hc hq hh)
    if (bounds C Q j).2<E then .lt else .gt

def compares (o : Ordering) (x y : ℝ) : Prop :=
  match o with
  | .lt => x<y
  | .eq => x=y
  | .gt => y<x

theorem result_spec (hc : 0<(C:ℝ)) (hq : (Q:ℝ)∈Icc (0:ℝ) (1/2)) (E : ℚ) :
    compares (result C Q E hc hq) (peak C Q) E := by
  rw [result]
  split
  · exact (hit_iff hc hq).mp (by assumption)
  rename_i hh
  let j := Nat.find (resolution hc hq hh)
  have he : resolved C Q E j=true := Nat.find_spec (resolution hc hq hh)
  have ht := certified hc hq j
  dsimp only [resolved] at he
  rw [decide_eq_true_eq] at he
  dsimp only
  split
  · rename_i ht₁
    exact ht.2.1.trans_lt (Rat.cast_lt.mpr ht₁)
  rename_i ht₂
  exact (Rat.cast_lt.mpr (he.resolve_left ht₂)).trans_le ht.1

theorem outcome_valid {o : Ordering} (hh : compares o x y) :
    (o≠.gt ↔ x≤y) ∧ (o=.eq ↔ x=y) := by
  cases o <;> simp only [compares] at hh
  · simp [hh.le,hh.ne]
  · simp [hh]
  simp [not_le.mpr hh,hh.ne']

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.resolution
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.result_spec
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.outcome_valid
