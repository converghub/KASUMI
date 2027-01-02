import medium_tail_criterion
import medium_tail_slab

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Coupled hiding elastic
open Material Set Filter MeasureTheory
open scoped RealInnerProductSpace NNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {L : Kernel H} {b : Body}

/-- The zero set only needs to contain one transverse rectangle in a box.
The determinant away from that rectangle can depend on all three labels. -/
theorem face_levels {a : H} {u v p : Vec}
    (hc : Icc u v ⊆ b.region) (hw : ∀ i, u i < v i) (hp : p ∈ Icc u v)
    (hz : ∀ y ∈ Icc u v, y 0 = p 0 → vol L a y = 0) :
    ThickLevels b (vol L a) := by
  have hs : ContDiff ℝ 1 (vol L a) :=
    (smooth_vol L).comp (f:=fun x : Vec => (a,x))
      ((contDiff_const (c:=a)).prodMk contDiff_id)
  obtain ⟨C,hC⟩ := b.compact.exists_bound_of_continuousOn
    (hs.continuous_fderiv le_rfl).continuousOn
  have h0 := hz p hp rfl
  have hpos := (norm_nonneg _).trans (hC p (hc hp))
  refine box_levels hc hw hp h0 (L:=C) ?_
  intro x hx
  let y : Vec := fun i => if i = 0 then p i else x i
  have hy : y ∈ Icc u v := by
    constructor
    · intro i
      by_cases hi : i = 0
      · simpa only [y,if_pos hi] using hp.1 i
      · simpa only [y,if_neg hi] using hx.1 i
    · intro i
      by_cases hi : i = 0
      · simpa only [y,if_pos hi] using hp.2 i
      · simpa only [y,if_neg hi] using hx.2 i
  have hd : ‖x - y‖ ≤ |x 0 - p 0| := by
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
    by_cases hi : i = 0 <;> simp [y,hi,Real.norm_eq_abs]
  have hv := (convex_Icc u v).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hs.differentiable le_rfl z) (fun z h => hC z (hc h)) hy hx
  rw [Real.norm_eq_abs,hz y hy (by simp [y]),← h0] at hv
  exact ((le_abs_self _).trans hv).trans (mul_le_mul_of_nonneg_left hd hpos)

def Axial (L : Kernel H) (b : Body) : Prop :=
  ∀ q : H, ∀ x ∈ b.region, ∀ y ∈ b.region, x 0 = y 0 → vol L q x = vol L q y

theorem axial_levels (hc : b.region = Icc (fun _ => (-1:ℝ)) (fun _ => 1))
    (ha : Axial L b) : LevelControl L b := by
  intro q _ p hp hz
  refine face_levels (p:=p) (a:=q) (L:=L) hc.symm.subset (fun _ => by norm_num) (hc ▸ hp) ?_
  intro x hx he
  exact (ha q x (hc.symm.subset hx) p hp he).trans hz

theorem axial_path [CompleteSpace H] {S : System H} {q : H}
    (hc : S.b.region = Icc (fun _ => (-1:ℝ)) (fun _ => 1))
    (ha : Axial S.L S.b) (hq : q ∈ Good S.L S.b.region) (v : H) :
    ∃ x, ∀ T : ℝ, 0 ≤ T → Weak S q v T x :=
  level_path (axial_levels hc ha) hq v

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.face_levels
#print axioms Kasumi.FreeBoundary.Medium.Tail.axial_levels
#print axioms Kasumi.FreeBoundary.Medium.Tail.axial_path
