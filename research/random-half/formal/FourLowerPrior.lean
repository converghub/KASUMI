import FourLowerFlow

/-! Two signed priors. The endpoint prior has four patterns of weight
thirteen. The intermediate prior has fifty-six patterns of weight one. -/
noncomputable section
namespace Kasumi.Grid.Four
open Finset

def slot (i : Site) : Fin 4 :=
  ![![0,1],![2,3],![2,3],![0,1]] i.1 i.2

def peak (j : Fin 4) (i : Site) : ℝ := if slot i = j then -1 else 1

def triples : Finset (Finset Site) := univ.powersetCard 3

def signField (S : Finset Site) (i : Site) : ℝ := if i ∈ S then -1 else 1

theorem peak_sign (j : Fin 4) (i : Site) : peak j i = 1 ∨ peak j i = -1 := by
  unfold peak
  split <;> simp

theorem signField_sign (S : Finset Site) (i : Site) :
    signField S i = 1 ∨ signField S i = -1 := by
  unfold signField
  split <;> simp

theorem peak_input (j : Fin 4) :
    Input G (mirror (peak j)) ∧ total A (mirror (peak j)) = 4 := by
  have hp : peak j (0,0) + peak j (0,1) + peak j (1,0) + peak j (1,1) = 2 := by
    fin_cases j <;> simp (config := {decide := true}) [peak,slot] <;> norm_num
  have hq : peak j (3,0) + peak j (3,1) + peak j (2,0) + peak j (2,1) = 2 := by
    change peak j (0,0) + peak j (0,1) + peak j (1,0) + peak j (1,1) = 2
    exact hp
  refine ⟨lift_four (peak_sign j) hp hq, ?_⟩
  rw [A, mirror_total (m := 2) (by decide),split_total,hp,hq]
  norm_num

theorem site_count : card (univ : Finset Site) = 8 := by
  simp [Site,HalfSite]

theorem triple_count : triples.card = 56 := by
  rw [triples,card_powersetCard,site_count]
  decide

theorem sign_total (S : Finset Site) :
    (∑ i, signField S i) = 8 - 2 * S.card := by
  have h (i : Site) : signField S i = 1 - 2 * (if i ∈ S then 1 else 0 : ℝ) := by
    unfold signField
    split <;> norm_num
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum,sum_boole,filter_mem_eq_inter,univ_inter,
    sum_const,site_count]
  norm_num

theorem triple_input (S : Finset Site) (hS : S ∈ triples) :
    Input G (mirror (signField S)) ∧ total A (mirror (signField S)) = 2 := by
  have ht : (∑ i, signField S i) = 2 := by
    rw [sign_total,(mem_powersetCard.mp hS).2]
    norm_num
  exact ⟨lift_two (signField_sign S) ht,(mirror_total (by decide) _).trans ht⟩

theorem peak_sum (i : Site) : (∑ j, peak j i) = 2 := by
  have h (j : Fin 4) : peak j i = 1 - (if slot i = j then 2 else 0 : ℝ) := by
    unfold peak
    split <;> norm_num
  simp_rw [h]
  rw [sum_sub_distrib,Fintype.sum_ite_eq,sum_const,card_fin]
  norm_num

private theorem skip (i : Site) :
    triples.filter (fun S => i ∉ S) = (univ.erase i).powersetCard 3 := by
  ext S
  simp [triples,subset_erase,and_comm,and_left_comm,and_assoc]

private theorem skip_size (i : Site) : (univ.erase i).card = 7 := by
  rw [card_erase_of_mem (mem_univ _),site_count]

theorem triple_sum (i : Site) : (∑ S ∈ triples, signField S i) = 14 := by
  have h (S : Finset Site) :
      signField S i = 2 * (if i ∉ S then 1 else 0 : ℝ) - 1 := by
    by_cases h : i ∈ S <;> norm_num [signField,h]
  have c : Nat.choose 7 3 = 35 := by decide
  simp_rw [h]
  rw [sum_sub_distrib,← mul_sum,sum_boole,skip,card_powersetCard,skip_size,c,sum_const,
    triple_count]
  norm_num

/-- The number of triples that avoid both sites only increases when
the second query repeats the first. -/
theorem triple_both (i j : Site) :
    20 ≤ (triples.filter (fun S => i ∉ S ∧ j ∉ S)).card := by
  have he : triples.filter (fun S => i ∉ S ∧ j ∉ S) =
      ((univ.erase i).erase j).powersetCard 3 := by
    ext S
    simp [triples,subset_erase,and_comm,and_left_comm,and_assoc]
  rw [he,card_powersetCard]
  by_cases hij : j = i
  · subst j
    rw [erase_idem,skip_size]
    decide
  · rw [card_erase_of_mem (mem_erase.mpr ⟨hij,mem_univ _⟩),skip_size]
    decide

end Kasumi.Grid.Four
#print axioms Kasumi.Grid.Four.peak_input
#print axioms Kasumi.Grid.Four.triple_input
#print axioms Kasumi.Grid.Four.triple_both
