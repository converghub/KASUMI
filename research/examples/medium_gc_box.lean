import medium_map

/-! Exact determinant bounds for independent entry intervals. The cofactor
gives a direction to round each entry, including singular matrices and
intervals of zero width. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Global
open Coupled hiding elastic
open Impact.Solid (cofactor)

def InBox (A lo hi : Mat) : Prop :=
  ∀ i j, lo i j ≤ A i j ∧ A i j ≤ hi i j

def Corner (A lo hi : Mat) : Prop :=
  ∀ i j, A i j = lo i j ∨ A i j = hi i j

def boxUpdate (A : Mat) (i j : Axis) (x : ℝ) : Mat :=
  fun r s => if (r,s) = (i,j) then x else A r s

theorem jac_box_update (A : Mat) (i j : Axis) (x : ℝ) :
    jac (boxUpdate A i j x) = jac A + (x - A i j) * cofactor A i j := by
  fin_cases i <;> fin_cases j <;>
    simp +decide [jac, Matrix.det_fin_three, boxUpdate, cofactor, Matrix.adjugate_fin_three] <;>
    ring

/-- Starting anywhere in the box, round to a corner without increasing
the determinant. The cofactor is recomputed at each step. -/
theorem box_corner_below {A lo hi : Mat} (ha : InBox A lo hi) :
    ∃ B, Corner B lo hi ∧ jac B ≤ jac A := by
  have round (S : Finset (Axis × Axis)) :
      ∃ B, InBox B lo hi ∧ jac B ≤ jac A ∧
        ∀ i j, (i,j) ∈ S → B i j = lo i j ∨ B i j = hi i j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨A, ha, le_rfl, by simp⟩
    | @insert k S _ ih =>
      obtain ⟨i,j⟩ := k
      obtain ⟨B,hb,hle,hs⟩ := ih
      obtain ⟨hl,hu⟩ := hb i j
      have step : ∃ x, (x = lo i j ∨ x = hi i j) ∧ (x - B i j) * cofactor B i j ≤ 0 := by
        rcases le_total 0 (cofactor B i j) with hc | hc
        · exact ⟨_, Or.inl rfl, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) hc⟩
        · exact ⟨_, Or.inr rfl, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) hc⟩
      obtain ⟨x,hx,hd⟩ := step
      refine ⟨boxUpdate B i j x, ?_, ?_, ?_⟩
      · intro r s
        by_cases he : (r,s) = (i,j)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          rcases hx with rfl | rfl <;> simp [boxUpdate, hl.trans hu]
        · simpa only [boxUpdate, if_neg he] using hb r s
      · rw [jac_box_update]
        exact (add_le_of_nonpos_right hd).trans hle
      · intro r s h
        rcases Finset.mem_insert.mp h with he | hm
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          simpa [boxUpdate] using hx
        · have he : (r,s) ≠ (i,j) := by
            intro e
            exact ‹(i,j) ∉ S› (e ▸ hm)
          simpa only [boxUpdate, if_neg he] using hs r s hm
  obtain ⟨B,_,hle,hs⟩ := round Finset.univ
  exact ⟨B, fun i j => hs i j (Finset.mem_univ _), hle⟩

theorem box_lower {A lo hi : Mat} {m : ℝ} (ha : InBox A lo hi)
    (hc : ∀ B, Corner B lo hi → m ≤ jac B) : m ≤ jac A := by
  obtain ⟨B,hb,hle⟩ := box_corner_below ha
  exact (hc B hb).trans hle

/-- For ordered endpoints, corner tests are both necessary and sufficient
for a uniform lower bound over the entire matrix box. -/
theorem box_lower_iff {lo hi : Mat} {m : ℝ} (h : ∀ i j, lo i j ≤ hi i j) :
    (∀ A, InBox A lo hi → m ≤ jac A) ↔ (∀ B, Corner B lo hi → m ≤ jac B) := by
  refine ⟨fun ha B hb => ha B ?_, fun hc _ ha => box_lower ha hc⟩
  intro i j
  rcases hb i j with he | he <;> simp [he, h i j]

end Kasumi.FreeBoundary.Medium.Global
end
#print axioms Kasumi.FreeBoundary.Medium.Global.jac_box_update
#print axioms Kasumi.FreeBoundary.Medium.Global.box_corner_below
#print axioms Kasumi.FreeBoundary.Medium.Global.box_lower
#print axioms Kasumi.FreeBoundary.Medium.Global.box_lower_iff
