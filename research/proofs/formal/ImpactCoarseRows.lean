import ImpactCoarseCartesian

/-! Uniform transverse rows split every normal slab into rectangular
cells. Joint faces are null, so the construction is valid as an exact
decomposition of three-dimensional volume. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge MeasureTheory Finset

def dy (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem dy_pos (n : ℕ) : 0 < dy n := by unfold dy; positivity

theorem dy_span (n : ℕ) : (n+1:ℝ)*dy n = 1 := by
  unfold dy
  field_simp

def rowBase (n : ℕ) (j : Fin (n+1)) : Base where
  a := j.val * dy n
  b := (j.val+1) * dy n
  c := 0
  d := 1
  low := mul_nonneg (by positivity) (dy_pos n).le
  tall := by linarith only [dy_pos n]
  high := (mul_le_mul_of_nonneg_right
    (show (j.val:ℝ)+1 ≤ n+1 by exact_mod_cast j.isLt) (dy_pos n).le).trans_eq (dy_span n)
  near := le_rfl
  deep := zero_le_one
  far := le_rfl

theorem row_height (n : ℕ) (j : Fin (n+1)) : height (rowBase n j) = dy n := by
  unfold height rowBase
  simp only
  ring

theorem row_area (n : ℕ) (j : Fin (n+1)) : area (rowBase n j) = dy n := by
  rw [area,row_height]
  simp [rowBase]

def belt (a b : ℝ) : Set Vec := (fun p : Vec => p 1) ⁻¹' Set.Ioc a b

def rows (n : ℕ) (j : Fin (n+1)) (μ : Measure Vec) :=
  μ.restrict (belt (j.val * dy n) ((j.val+1)*dy n))

variable {l r a b c Y : ℝ} {n : ℕ}

theorem belts_join (μ : Measure Vec) (ha : a ≤ b) (hb : b ≤ c) :
    μ.restrict (belt a c) = μ.restrict (belt a b) + μ.restrict (belt b c) := by
  rw [belt,←Set.Ioc_union_Ioc_eq_Ioc ha hb,Set.preimage_union,Measure.restrict_union
    ((Set.Ioc_disjoint_Ioc_of_le le_rfl).preimage _) (measurableSet_Ioc.preimage (measurable_pi_apply _))]
  rfl

theorem belts_span (μ : Measure Vec) (hy : 0 ≤ Y) (n : ℕ) :
    (∑ j : Fin n, μ.restrict (belt (j.val * Y) ((j.val+1)*Y))) =
      μ.restrict (belt 0 (n*Y)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => μ.restrict (belt (j * Y) ((j+1)*Y)))]
  induction n with
  | zero => simp [belt]
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ,
      belts_join μ (show 0 ≤ (n:ℝ)*Y by positivity)
        (show (n:ℝ)*Y ≤ (n+1)*Y by linarith only [hy])]

theorem row_partition (n : ℕ) (l r : ℝ) : slab l r = ∑ j, rows n j (slab l r) := by
  have hz : ∀ᵐ p : Vec ∂volume, p 1 ≠ 0 :=
    Measure.ae_eval_ne (fun _ : Axis => (volume : Measure ℝ)) 1 0
  have he : ∀ᵐ p ∂slab l r, p ∈ belt 0 1 := by
    filter_upwards [slab_ae l r,ae_restrict_of_ae hz] with p hp hn
    exact ⟨hp.2.2.1.1.lt_of_ne hn.symm,hp.2.2.1.2⟩
  unfold rows
  rw [belts_span _ (dy_pos n).le,Nat.cast_succ,dy_span,
    Measure.restrict_eq_self_of_ae_mem he]

theorem row_restrict (n : ℕ) (j : Fin (n+1)) (l r : ℝ) :
    rows n j (slab l r) = box (rowBase n j) l r := by
  have hz : ∀ᵐ p : Vec ∂volume, p 1 ≠ j.val * dy n :=
    Measure.ae_eval_ne (fun _ : Axis => (volume : Measure ℝ)) 1 _
  apply Measure.restrict_congr_set
  filter_upwards [slab_ae l r,ae_restrict_of_ae hz] with p hp hn
  apply propext
  change p 1 ∈ Set.Ioc _ _ ↔ p 1 ∈ Set.Icc _ _ ∧ p 2 ∈ Set.Icc (0:ℝ) 1
  exact ⟨fun h => ⟨⟨h.1.le,h.2⟩,hp.2.2.2⟩,fun h => ⟨h.1.1.lt_of_ne hn.symm,h.1.2⟩⟩

theorem box_split_volume (B : Base) (hl : l ≤ a) (hr : a ≤ r) :
    (box B l r).real (Plane a) = (a-l)*area B ∧
    (box B l r).real (Plane a)ᶜ = (r-a)*area B := by
  have ha : (box B l r).restrict (Plane a) = box B l a := by
    rw [box,Measure.restrict_comm (measurable_plane a),slab_left hr]
    rfl
  have hb : (box B l r).restrict (Plane a)ᶜ = box B a r := by
    rw [box,Measure.restrict_comm (measurable_plane a).compl,slab_right hl]
    rfl
  have hv := (congrArg (fun μ : Measure Vec => μ.real Set.univ) ha).trans (box_volume B hl)
  have hw := (congrArg (fun μ : Measure Vec => μ.real Set.univ) hb).trans (box_volume B hr)
  simpa only [measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter] using And.intro hv hw

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.dy_pos
#print axioms Kasumi.Impact.Coarse.dy_span
#print axioms Kasumi.Impact.Coarse.row_height
#print axioms Kasumi.Impact.Coarse.row_area
#print axioms Kasumi.Impact.Coarse.belts_join
#print axioms Kasumi.Impact.Coarse.belts_span
#print axioms Kasumi.Impact.Coarse.row_partition
#print axioms Kasumi.Impact.Coarse.row_restrict
#print axioms Kasumi.Impact.Coarse.box_split_volume
