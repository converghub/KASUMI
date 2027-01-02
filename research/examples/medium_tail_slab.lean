import medium_tail_layers

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Coupled Set MeasureTheory

/-- In a sub-box, the low determinant set contains an axial interval of
width r/D times the full transverse rectangle. The axial interval can
slide against either end face. -/
theorem slab_volume {b : Body} {u v p : Vec}
    (hc : Icc u v ⊆ b.region) (hp : p ∈ Icc u v) {D r : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hw : r ≤ D * (v 0 - u 0))
    {J : Vec → ℝ} (hl : ∀ x ∈ Icc u v, J x ≤ D * |x 0 - p 0|) :
    (v 1-u 1)*(v 2-u 2)/D * r ≤ b.vol.real {x | J x ≤ r} := by
  let a := r/D
  have ha : 0 < a := div_pos hr hD
  have had : D * a = r := mul_div_cancel₀ _ hD.ne'
  have hu : a ≤ v 0 - u 0 := (div_le_iff₀' hD).mpr hw
  let z := max (u 0) (p 0-a)
  have hz : z ≤ p 0 := max_le (hp.1 0) (sub_le_self _ ha.le)
  have hz' : z + a ≤ v 0 := by
    rw [← le_sub_iff_add_le]
    exact max_le (by linarith) (sub_le_sub_right (hp.2 0) a)
  let l : Vec := fun i => if i = 0 then z else u i
  let h : Vec := fun i => if i = 0 then z + a else v i
  have hn : l ≤ h := by
    intro i
    by_cases he : i = 0
    · simp [l,h,he,ha.le]
    · simpa only [l,h,if_neg he] using (hp.1 i).trans (hp.2 i)
  have hs : Icc l h ⊆ Icc u v := by
    refine Icc_subset_Icc (fun i => ?_) (fun i => ?_)
    · by_cases he : i = 0
      · simp [he,l,z]
      · simp [he,l]
    · by_cases he : i = 0
      · simpa [he,h] using hz'
      · simp [he,h]
  have ht : Icc l h ⊆ {x | J x ≤ r} := by
    intro x hx
    have h₁ : z ≤ x 0 := by simpa [l] using hx.1 0
    have h₂ : x 0 ≤ z+a := by simpa [h] using hx.2 0
    have h₃ : |x 0 - p 0| ≤ a := by
      have hpz : p 0 - a ≤ z := le_max_right _ _
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact (hl x (hs hx)).trans ((mul_le_mul_of_nonneg_left h₃ hD.le).trans_eq had)
  refine le_trans ?_ (measureReal_mono ht)
  rw [Body.vol, measureReal_restrict_apply measurableSet_Icc,
    inter_eq_self_of_subset_left (hs.trans hc), measureReal_def,
    Real.volume_Icc_pi_toReal hn, Fin.prod_univ_three]
  simp [l,h,a]
  apply le_of_eq
  ring

theorem box_levels {b : Body} {u v p : Vec} (hc : Icc u v ⊆ b.region)
    (hw : ∀ i, u i < v i) (hp : p ∈ Icc u v)
    {J : Vec → ℝ} (h0 : J p = 0) {L : ℝ}
    (hl : ∀ x ∈ Icc u v, J x - J p ≤ L * |x 0 - p 0|) :
    ThickLevels b J := by
  let D := max 1 L
  have hd : 0 < D := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨(v 1-u 1)*(v 2-u 2)/D,div_pos
    (mul_pos (sub_pos.mpr (hw 1)) (sub_pos.mpr (hw 2))) hd,?_⟩
  intro s hs
  have hr := lt_min hs (mul_pos hd (sub_pos.mpr (hw 0)))
  refine ⟨_,⟨hr,min_le_left ..⟩,slab_volume hc hp hd hr (min_le_right ..) ?_⟩
  intro x hx
  simpa only [h0,sub_zero] using
    (hl x hx).trans (mul_le_mul_of_nonneg_right (le_max_right 1 L) (abs_nonneg _))

theorem slab_levels {b : Body} (hc : b.region = Icc (fun _ => (-1:ℝ)) (fun _ => 1))
    {J : Vec → ℝ} {p : Vec} (hp : p ∈ b.region) (h0 : J p = 0)
    {L : ℝ} (hl : ∀ x ∈ b.region, J x ≤ L * |x 0 - p 0|) : ThickLevels b J := by
  rw [hc] at hp hl
  refine box_levels hc.symm.subset (fun _ => by norm_num) hp h0 (L:=L) ?_
  simpa only [h0,sub_zero] using hl

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.slab_volume
#print axioms Kasumi.FreeBoundary.Medium.Tail.box_levels
#print axioms Kasumi.FreeBoundary.Medium.Tail.slab_levels
