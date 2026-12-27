import SimplexRestrict

/-! At a control row, changing any k occurrences of the moved vertex
has the same result after sorting. This justifies choosing the first
k occurrences, with the binomial coefficient as multiplicity. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {d p : ℕ}

def positions (w : Row d p) (i : Side (Fin d)) := univ.filter (fun k => w k = i)
def replaceAt (w : Row d p) (j : Side (Fin d)) (T : Finset (Fin p)) (k : Fin p) :=
  if k ∈ T then j else w k

theorem count_orbit {v w : Row d p} (h : labelCount v = labelCount w) :
    v ∈ orbitWords w := by
  have hc (f : Side (Fin d)) :
      Fintype.card {i // v i = f} = Fintype.card {i // w i = f} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact congrFun h f
  let e := fun f => Fintype.equivOfCardEq (hc f)
  let σ := ((Equiv.sigmaFiberEquiv v).symm.trans (Equiv.sigmaCongrRight e)).trans
    (Equiv.sigmaFiberEquiv w)
  exact mem_image.mpr ⟨σ,mem_univ _,funext fun k => (e (v k) ⟨k,rfl⟩).property⟩

theorem count_change {w : Row d p} {i : Side (Fin d)} {T : Finset (Fin p)}
    (hT : T ⊆ positions w i) (j f : Side (Fin d)) :
    labelCount (replaceAt w j T) f + T.card * (if i = f then 1 else 0) =
    labelCount w f + T.card * (if j = f then 1 else 0) := by
  have he (k : Fin p) :
      (if replaceAt w j T k = f then (1:ℕ) else 0) + (if k ∈ T then 1 else 0) *
        (if i = f then 1 else 0) =
      (if w k = f then 1 else 0) + (if k ∈ T then 1 else 0) * (if j = f then 1 else 0) := by
    by_cases hk : k ∈ T
    · simp only [replaceAt,if_pos hk,(mem_filter.mp (hT hk)).2,one_mul,add_comm]
    · simp [replaceAt,hk]
  have hu : (∑ k : Fin p, if k ∈ T then 1 else 0) = T.card := by simp
  have hh := sum_congr (s₁ := univ) rfl (fun k _ => he k)
  simp only [sum_add_distrib,← sum_mul,hu] at hh
  simpa only [labelCount,sum_boole] using hh

theorem choice_invariant {w : Row d p} {i : Side (Fin d)} {T U : Finset (Fin p)}
    (hT : T ⊆ positions w i) (hU : U ⊆ positions w i) (hc : T.card = U.card)
    (j : Side (Fin d)) :
    replaceAt w j T ∈ orbitWords (replaceAt w j U) := by
  apply count_orbit
  funext f
  have ht := count_change hT j f
  rw [hc] at ht
  exact Nat.add_right_cancel (ht.trans (count_change hU j f).symm)

theorem select_positions (S : Finset (Fin p)) :
    ∃ pick : ℕ → Finset (Fin p), ∀ k ≤ S.card, pick k ∈ powersetCard k S := by
  have h (k : ℕ) : ∃ T : Finset (Fin p), k ≤ S.card → T ∈ powersetCard k S := by
    by_cases hk : k ≤ S.card
    · obtain ⟨T,hT⟩ := card_pos.mp (show 0 < (powersetCard k S).card from
        by rw [card_powersetCard]; exact Nat.choose_pos hk)
      exact ⟨T,fun _ => hT⟩
    · exact ⟨∅,fun e => (hk e).elim⟩
  exact ⟨fun k => Classical.choose (h k),fun k => Classical.choose_spec (h k)⟩

theorem sorted_change {w : Row d p} {f j : Side (Fin d)} (hw : w ∈ faceRows f p)
    (hj : j ≠ f) (T : Finset (Fin p)) :
    sortedWord (replaceAt w j T) ∈ faceRows f p := by
  apply active_sorted
  intro k
  rw [replaceAt]
  split
  · exact hj
  · exact ((mem_face_rows _ _).mp hw).2 k

end Kasumi.Simplex

#print axioms Kasumi.Simplex.count_orbit
#print axioms Kasumi.Simplex.count_change
#print axioms Kasumi.Simplex.choice_invariant
#print axioms Kasumi.Simplex.select_positions
#print axioms Kasumi.Simplex.sorted_change
