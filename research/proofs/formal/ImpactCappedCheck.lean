import ImpactReceipt
import ImpactQuadraticEnds

/-! Move each site by its scaled gradient and subtract the corresponding
quadratic energy. The ordinary two-way tangent scan then checks the capped table. -/
namespace Kasumi.Impact.Envelope.CappedCheck
open Receipt

/-- The transformed tangent gap is the original penalized gap times `2 * D^3`. -/
def shifted (D t : ℤ) (a : Row) : Row :=
  ⟨2 * (D*a.τ + t*a.P), 2 * (D*a.s - t*a.T),
    2*D*D*a.U - t*(a.P*a.P + a.T*a.T), a.P, a.T⟩

def check (D t : ℤ) (rows : List Row) : Bool :=
  decide (0 < D ∧ 0 < t) && rows.all positiveRow && checkPairs 1 (rows.map (shifted D t))

def hidden (rows : List Row) (l r : Fin rows.length) : Bool :=
  rows.all fun a => decide (a.τ ≠ (rows.get r).τ ∨ a.s ≠ (rows.get l).s)

variable {D t : ℤ} {rows : List Row} {l r : Fin rows.length}

theorem shifted_positive (hD : 0 < D) (ht : 0 < t) {a : Row} (h : positiveRow a = true) :
    positiveRow (shifted D t a) = true := by
  obtain ⟨hτ,hP,hT⟩ := of_decide_eq_true h
  exact decide_eq_true ⟨mul_pos (by decide) (add_pos (mul_pos hD hτ) (mul_pos ht hP)),hP,hT⟩

theorem strict_penalized (hD : 0 < D) (ht : 0 < t) {a b : Row}
    (ha : positiveRow a = true) (hb : positiveRow b = true)
    (h : below 1 (shifted D t a) (shifted D t b) = true) :
    supportPlane (reading D a) (reading D b).τ (reading D b).s +
      penalty (value D t) (reading D b).P (reading D b).T (reading D a).P (reading D a).T <
      (reading D b).U := by
  have hR : 0 < (D : ℝ) := Int.cast_pos.mpr hD
  have hp := Int.cast_lt (R := ℝ) |>.mpr
    (below_sound (shifted_positive hD ht ha) (shifted_positive hD ht hb) h)
  simp only [plane, shifted] at hp
  push_cast at hp
  simp only [supportPlane, penalty, reading, value]
  rw [← sub_pos, ← mul_pos_iff_of_pos_left (show 0 < 2 * (D : ℝ)^3 by positivity)]
  convert sub_pos.mpr hp using 1
  field_simp
  ring

theorem sound (h : check D t rows = true) :
    0 < value D t ∧ FitsTable (value D t) (table D rows) := by
  rw [check, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hD,ht⟩ := of_decide_eq_true h.1.1
  have hpos := fun i : Fin rows.length => h.1.2 _ (rows.get_mem i)
  refine ⟨value_pos hD ht, ?_, ?_⟩
  · intro i
    obtain ⟨hτ,hP,hT⟩ := of_decide_eq_true (hpos i)
    exact ⟨value_pos hD hτ, value_pos hD hP, value_pos hD hT⟩
  intro i j hij
  have hp := List.pairwise_iff_get.mp (List.pairwise_map.mp (all_pairs h.2))
  apply strict_penalized hD ht (hpos i) (hpos j)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (hp i j hlt).1
  · exact (hp j i hgt).2

theorem away (hD : 0 < D) (h : hidden rows l r = true) :
    target (table D rows) l r ∉ Set.range (site ∘ table D rows) := by
  rw [hidden, List.all_eq_true] at h
  rintro ⟨i,he⟩
  rcases of_decide_eq_true (h _ (rows.get_mem i)) with hτ | hs
  · exact value_ne hD hτ (congrArg (fun x : Plane => x 0) he)
  · exact value_ne hD hs (congrArg (fun x : Plane => x 1) he)

end Kasumi.Impact.Envelope.CappedCheck
#print axioms Kasumi.Impact.Envelope.CappedCheck.shifted_positive
#print axioms Kasumi.Impact.Envelope.CappedCheck.strict_penalized
#print axioms Kasumi.Impact.Envelope.CappedCheck.sound
#print axioms Kasumi.Impact.Envelope.CappedCheck.away
