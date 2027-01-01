import sweep_line

/-! Finite rank-one patches have a common positive-volume neighbourhood.
The pressure barrier closes both ends of a compact search interval even
when individual elements would invert at different displacements. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material.Sweep
open Set

variable {ι : Type*}

def Safe (E : ι → Element) (x : ℝ) := ∀ i, 0 < J (E i) x

theorem safe_zero (E : ι → Element) : Safe E 0 := fun i => positive (E i)

theorem jac_continuous (e : Element) : Continuous (J e) := by
  have he : J e = (fun x => J e 0 + x*(J e 1 - J e 0)) := funext (affine e)
  rw [he]
  fun_prop

theorem safe_convex (E : ι → Element) : Convex ℝ {x | Safe E x} := by
  intro x hx y hy a b ha hb hab i
  have he : J (E i) (a • x + b • y) = a * J (E i) x + b * J (E i) y := by
    rw [affine (E i) (a • x + b • y), affine (E i) x, affine (E i) y]
    simp only [smul_eq_mul]
    linear_combination -J (E i) 0 * hab
  rw [he]
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_add] at hab
    rw [← h,hab,zero_mul,zero_add,one_mul]
    exact hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hx i)) (mul_nonneg hb (hy i).le)

variable [Fintype ι]

def stored (E : ι → Element) (x : ℝ) := ∑ i, W (E i) x

theorem safe_open (E : ι → Element) : IsOpen {x | Safe E x} := by
  unfold Safe
  rw [setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (jac_continuous (E i))

/-- On either side, stop at the radius or at a determinant whose
pressure contribution reaches the prescribed level. -/
theorem section_frame (E : ι → Element) {R A : ℝ} (hr : 0 < R) (ha : 0 < A) :
    ∃ l u : ℝ, l < 0 ∧ 0 < u ∧ (∀ x ∈ Icc l u, Safe E x) ∧
      (l = -R ∨ ∃ i, J (E i) l ≤ (E i).p/A) ∧
      (u = R ∨ ∃ i, J (E i) u ≤ (E i).p/A) := by
  let d := fun i => min (J (E i) 0 / 2) ((E i).p/A)
  have hd (i) : 0 < d i := lt_min (half_pos (positive _)) (div_pos (E i).hp ha)
  let K := Icc (-R) R ∩ {x | ∀ i, d i ≤ J (E i) x}
  let U := Ioo (-R) R ∩ {x | ∀ i, d i < J (E i) x}
  have hK : IsCompact K := by
    refine isCompact_Icc.inter_right ?_
    rw [setOf_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (jac_continuous (E i))
  have hU : IsOpen U := by
    refine isOpen_Ioo.inter ?_
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (jac_continuous (E i))
  have hsub : U ⊆ K := fun _ hx =>
    ⟨Ioo_subset_Icc_self hx.1,fun i => (hx.2 i).le⟩
  have hz : (0 : ℝ) ∈ U := ⟨⟨neg_lt_zero.mpr hr,hr⟩, fun i =>
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self (positive (E i)))⟩
  have hne : K.Nonempty := ⟨0,hsub hz⟩
  obtain ⟨l,hl⟩ := hK.exists_isLeast hne
  obtain ⟨u,hu⟩ := hK.exists_isGreatest hne
  have hmid (x : ℝ) (hx : x ∈ U) : l < x ∧ x < u := by
    obtain ⟨a,b,⟨ha',hb'⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
    obtain ⟨y,hy,hy'⟩ := exists_between ha'
    obtain ⟨z,hz',hz''⟩ := exists_between hb'
    exact ⟨lt_of_le_of_lt (hl.2 (hsub (hab ⟨hy,hy'.trans hb'⟩))) hy',
      lt_of_lt_of_le hz' (hu.2 (hsub (hab ⟨ha'.trans hz',hz''⟩)))⟩
  obtain ⟨hlz,hzu⟩ := hmid 0 hz
  have hs (x : ℝ) (hx : x ∈ K) : Safe E x := fun i => lt_of_lt_of_le (hd i) (hx.2 i)
  have guard (x : ℝ) (hx : x ∈ Ioo (-R) R) (ho : x ∉ U) : ∃ i, J (E i) x ≤ (E i).p/A := by
    by_contra! hn
    exact ho ⟨hx,fun i => lt_of_le_of_lt (min_le_right _ _) (hn i)⟩
  refine ⟨l,u,hlz,hzu,fun _ hx => (safe_convex E).ordConnected.out (hs l hl.1)
    (hs u hu.1) hx, ?_, ?_⟩
  · rcases hl.1.1.1.eq_or_lt with he|hb
    · exact Or.inl he.symm
    · exact Or.inr (guard l ⟨hb,hlz.trans hr⟩ fun h => (lt_irrefl l) (hmid l h).1)
  · rcases hu.1.1.2.eq_or_lt with he|hb
    · exact Or.inl he
    · exact Or.inr (guard u ⟨(neg_lt_zero.mpr hr).trans hzu,hb⟩
        fun h => (lt_irrefl u) (hmid u h).2)

theorem stored_nonneg {E : ι → Element} {x : ℝ} (hx : Safe E x) : 0 ≤ stored E x :=
  Finset.sum_nonneg fun i _ => (div_pos (E i).hp (hx i)).le.trans (barrier (hx i))

theorem stored_barrier {E : ι → Element} {x : ℝ} (hx : Safe E x) (i : ι) :
    (E i).p / J (E i) x ≤ stored E x := by
  apply (barrier (hx i)).trans
  exact Finset.single_le_sum
    (fun j _ => (div_pos (E j).hp (hx j)).le.trans (barrier (hx j))) (Finset.mem_univ i)

theorem section_bounds (E : ι → Element) {R : ℝ} (hr : 0 < R) (B : ℝ) :
    ∃ l u : ℝ, l < 0 ∧ 0 < u ∧ (∀ x ∈ Icc l u, Safe E x) ∧
      (l = -R ∨ B ≤ stored E l) ∧ (u = R ∨ B ≤ stored E u) := by
  have ha : 0 < |B| + 1 := by positivity
  obtain ⟨l,u,hl,hu,hs,hlo,hhi⟩ := section_frame E hr ha
  have bound (x : ℝ) (hx : x ∈ Icc l u) (he : ∃ i, J (E i) x ≤ (E i).p/(|B| + 1)) :
      B ≤ stored E x := by
    obtain ⟨i,hi⟩ := he
    have ht : B ≤ |B| + 1 := (le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)
    refine ht.trans (le_trans ?_ (stored_barrier (hs x hx) i))
    rw [le_div_iff₀ (hs x hx i),mul_comm]
    exact (le_div_iff₀ ha).mp hi
  have hlu := (hl.trans hu).le
  exact ⟨l,u,hl,hu,hs,hlo.imp_right (bound l (left_mem_Icc.mpr hlu)),
    hhi.imp_right (bound u (right_mem_Icc.mpr hlu))⟩

end Kasumi.FreeBoundary.Material.Sweep
end
#print axioms Kasumi.FreeBoundary.Material.Sweep.safe_zero
#print axioms Kasumi.FreeBoundary.Material.Sweep.jac_continuous
#print axioms Kasumi.FreeBoundary.Material.Sweep.safe_convex
#print axioms Kasumi.FreeBoundary.Material.Sweep.safe_open
#print axioms Kasumi.FreeBoundary.Material.Sweep.section_frame
#print axioms Kasumi.FreeBoundary.Material.Sweep.stored_nonneg
#print axioms Kasumi.FreeBoundary.Material.Sweep.stored_barrier
#print axioms Kasumi.FreeBoundary.Material.Sweep.section_bounds
