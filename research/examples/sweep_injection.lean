import sweep_mesh

/-! A global separation test for a conforming piecewise affine displacement.
The common displacement on closed cells fixes the traces at faces and
vertices. A positive determinant on individual elements alone is insufficient. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material.Sweep
open Coupled hiding elastic
open Set Filter
open scoped Topology NNReal

/-- The matrices are displacement gradients (deformation gradient minus I).
Only the reference tank must be convex. Cells may have arbitrary closed shape. -/
structure CellCover {κ : Type*} (K : κ → Set Vec) (tank : Set Vec)
    (q : Vec → Vec) (H : κ → Mat) (L : ℝ) : Prop where
  convex : Convex ℝ tank
  closed : ∀ i, IsClosed (K i)
  cover : ∀ x ∈ tank, ∃ i, x ∈ K i
  affine : ∀ i, ∀ x ∈ K i, ∀ y ∈ K i, ∀ a : Axis,
    q x a - q y a = ∑ b, H i a b * (x b - y b)
  rows : ∀ i a, ∑ b, |H i a b| ≤ L
  nonneg : 0 ≤ L

variable {κ : Type*} {K : κ → Set Vec} {tank : Set Vec}
  {q : Vec → Vec} {H : κ → Mat} {L : ℝ}

theorem cell_bound (c : CellCover K tank q H L) {i : κ} {x y : Vec}
    (hx : x ∈ K i) (hy : y ∈ K i) :
    ‖q x - q y‖ ≤ L * ‖x - y‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg c.nonneg (norm_nonneg _))).mpr
  intro a
  rw [Pi.sub_apply,Real.norm_eq_abs,c.affine i x hx y hy a]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ b, |H i a b| * ‖x-y‖ := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (x-y) b
    _ ≤ L * ‖x-y‖ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (c.rows i a) (norm_nonneg _)

variable [Finite κ]

theorem closed_star (c : CellCover K tank q H L) (x : Vec) :
    ∀ᶠ y in 𝓝 x, ∀ i, y ∈ K i → x ∈ K i := by
  refine eventually_all.mpr fun i => ?_
  by_cases h : x ∈ K i
  · exact Eventually.of_forall fun _ _ => h
  · exact ((c.closed i).isOpen_compl.eventually_mem h).mono fun _ hy he => False.elim (hy he)

theorem covered_continuous (c : CellCover K tank q H L) : ContinuousOn q tank := by
  have ht : tank ⊆ ⋃ i, K i := fun x hx => mem_iUnion.mpr (c.cover x hx)
  refine ContinuousOn.mono ((locallyFinite_of_finite K).continuousOn_iUnion c.closed ?_) ht
  intro i
  suffices LipschitzOnWith (⟨L,c.nonneg⟩ : ℝ≥0) q (K i) from this.continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm]
  exact cell_bound c hx hy

/-- Propagate along a segment by continuous induction. At a crossing, all
nearby cells contain the crossing point. No transverse crossing or finite
list of crossing times is assumed. -/
theorem tank_bound (c : CellCover K tank q H L) {x y : Vec}
    (hx : x ∈ tank) (hy : y ∈ tank) : ‖q y - q x‖ ≤ L * ‖y-x‖ := by
  let P : ℝ → Vec := fun t => (1-t) • x + t • y
  have hp : Continuous P := by unfold P; fun_prop
  have hm : MapsTo P (Icc 0 1) tank := by
    intro t ht
    exact c.convex hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  let good := {t : ℝ | ‖q (P t) - q x‖ ≤ L*t*‖y-x‖}
  have hc : IsClosed (good ∩ Icc 0 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le
      (((covered_continuous c).comp hp.continuousOn hm).sub continuousOn_const).norm
      (by fun_prop)
  have h0 : (0:ℝ) ∈ good := by simp [good,P]
  have hstep : ∀ t ∈ good ∩ Ico 0 1, good ∈ 𝓝[>] t := by
    rintro t ⟨ht,hpos,hu⟩
    have hs := (hp.continuousAt (x := t)).eventually (closed_star c (P t))
    filter_upwards [Ioc_mem_nhdsGT hu, mem_nhdsWithin_of_mem_nhds hs] with u hu' hstar
    obtain ⟨i,hi⟩ := c.cover (P u) (hm ⟨hpos.trans hu'.1.le,hu'.2⟩)
    have hd := cell_bound c hi (hstar i hi)
    have diff : P u - P t = (u-t) • (y-x) := by
      ext a
      simp only [P,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [diff,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hu'.1)] at hd
    change ‖q (P u) - q x‖ ≤ L*u*‖y-x‖
    have hq := norm_add_le (q (P u)-q (P t)) (q (P t)-q x)
    rw [sub_add_sub_cancel] at hq
    change ‖q (P t) - q x‖ ≤ L*t*‖y-x‖ at ht
    exact hq.trans ((add_le_add hd ht).trans_eq (by ring))
  have h1 := hc.Icc_subset_of_forall_mem_nhdsWithin h0 hstep (right_mem_Icc.mpr zero_le_one)
  simpa only [good,mem_setOf_eq,P,sub_self,zero_smul,one_smul,zero_add,mul_one] using h1

theorem separation (c : CellCover K tank q H L) {x y : Vec}
    (hx : x ∈ tank) (hy : y ∈ tank) :
    (1-L)*‖x-y‖ ≤ ‖(x+q x)-(y+q y)‖ := by
  have h := tank_bound c hy hx
  have ht := norm_sub_le ((x+q x)-(y+q y)) (q x-q y)
  rw [show (x+q x)-(y+q y)-(q x-q y) = x-y by abel] at ht
  linarith only [ht,h]

theorem no_overlap (c : CellCover K tank q H L) (hl : L < 1) :
    InjOn (fun x => x + q x) tank := by
  intro x hx y hy he
  have h := separation c hx hy
  change x + q x = y + q y at he
  rw [he,sub_self,norm_zero] at h
  by_contra hne
  exact (not_lt_of_ge h) (mul_pos (sub_pos.mpr hl) (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))

end Kasumi.FreeBoundary.Material.Sweep
end
#print axioms Kasumi.FreeBoundary.Material.Sweep.cell_bound
#print axioms Kasumi.FreeBoundary.Material.Sweep.closed_star
#print axioms Kasumi.FreeBoundary.Material.Sweep.covered_continuous
#print axioms Kasumi.FreeBoundary.Material.Sweep.tank_bound
#print axioms Kasumi.FreeBoundary.Material.Sweep.separation
#print axioms Kasumi.FreeBoundary.Material.Sweep.no_overlap
