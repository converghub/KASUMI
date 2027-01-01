import horizon_overlap
import horizon_mach

noncomputable section
namespace Kasumi.FreeBoundary.Horizon.Boxes
open Coupled hiding elastic
open Set Metric Filter Traction
open scoped Topology

variable {m : Motion} {a T U : ℝ}
variable {water object : Set Vec} {hw : MeasurableSet water} {ho : MeasurableSet object}

/-- A common material map but potentially two velocities at a touching
surface. C¹ extension is required only at the two indicated labels when
continuing past contact. -/
def Nonpenetrating (m : Motion) (b : Body) (T U : ℝ) : Prop :=
  Evolution m b 0 T (v U) ∧
  (∀ t ∈ Icc 0 T, Disjoint (interior (m.pos t '' cube (-2))) (interior (m.pos t '' cube 2))) ∧
  (0 < U → 1/U < T → ContDiffAt ℝ 1 (sweepPos m) (1/U,-e) ∧ ContDiffAt ℝ 1 (sweepPos m) (1/U,e))

theorem separate_interiors {t : ℝ} (ht : t*U ≤ 1) :
    Disjoint (interior ((coast (v U)).pos t '' cube (-2)))
      (interior ((coast (v U)).pos t '' cube 2)) := by
  let f : Vec → ℝ := fun x => x 0
  have hm : IsOpenMap f := isOpenMap_eval 0
  have hc : Continuous f := continuous_apply 0
  have hcoord (k : ℝ) (y : Vec) (hy : y ∈ cube k) : |y 0 - k| ≤ 1 := by
    rw [cube,mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg zero_le_one] at hy
    simpa [e,Real.norm_eq_abs] using hy 0
  have hl : (coast (v U)).pos t '' cube (-2) ⊆ f ⁻¹' Iic 0 := by
    rintro _ ⟨y,hy,rfl⟩
    have hy' := (abs_le.mp (hcoord _ y hy)).2
    change (y + t • v U y) 0 ≤ 0
    rw [left U (x := y) (by linarith)]
    simp [e]
    linarith
  have hr : (coast (v U)).pos t '' cube 2 ⊆ f ⁻¹' Ici 0 := by
    rintro _ ⟨y,hy,rfl⟩
    have hy' := (abs_le.mp (hcoord _ y hy)).1
    change 0 ≤ (y + t • v U y) 0
    rw [right U (x := y) (by linarith)]
    simp [e]
    linarith
  apply Disjoint.mono (interior_mono hl) (interior_mono hr)
  rw [← hm.preimage_interior_eq_interior_preimage hc,← hm.preimage_interior_eq_interior_preimage hc,
    interior_Iic,interior_Ici]
  exact Set.disjoint_left.mpr fun x hx hy => lt_asymm (show f x < 0 from hx) hy

theorem touch_interval (hw : MeasurableSet water) (ho : MeasurableSet object)
    (_ht : 0 ≤ T) (hu : 0 ≤ U) :
    (∃ m, Nonpenetrating m (body water object hw ho) T U) ↔ T * U ≤ 1 := by
  constructor
  · rintro ⟨m,h,hd,hr⟩
    by_contra! he
    have hp := lt_of_le_of_ne hu (by rintro rfl; norm_num at he)
    have hs := (div_lt_iff₀ hp).mpr he
    obtain ⟨s,⟨hs',hk⟩,hk'⟩ := ((overlap h hp hs (hr hp hs).1 (hr hp hs).2).and
      (show ∀ᶠ s in 𝓝[>] (1/U), 1/U < s from self_mem_nhdsWithin)).exists
    exact Set.disjoint_left.mp (hd s ⟨(one_div_pos.mpr hp).le.trans hk'.le,hs'⟩) hk.1 hk.2
  · intro he
    refine ⟨coast (v U),launch (data hw ho _) (by simp [dilation]),fun _ hs =>
      separate_interiors ((mul_le_mul_of_nonneg_right hs.2 hu).trans he),?_⟩
    intro _ _
    have hf : ContDiff ℝ 1 (sweepPos (coast (v U))) := sweep_c1 (data hw ho U).smooth
    exact ⟨hf.contDiffAt,hf.contDiffAt⟩

end Kasumi.FreeBoundary.Horizon.Boxes
end
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.separate_interiors
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.touch_interval
