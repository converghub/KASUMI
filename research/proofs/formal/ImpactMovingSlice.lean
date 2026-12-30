import ImpactMovingWall

/-! Every time slice meets each spatial chart in a null set for the
three-dimensional slice measure. Thus both one-sided slice integrals
are transported for every fixed time, including event times. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine MeasureTheory Set Control

theorem ins_zero_succ {n : ℕ} (t : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    ins 0 t y i.succ = y i := by
  simpa only [Fin.zero_succAbove] using ins_other 0 t y i

theorem project_slice (i : Axis) (t b : ℝ) (v : Fin 2 → ℝ) :
    project i.succ (ins 0 t (ins i b v)) = ins 0 t v := by
  funext j
  cases j using Fin.cases
  · simp only [project,Fin.succ_succAbove_zero,ins_self]
  simp only [project,Fin.succ_succAbove_succ,ins_zero_succ,ins_other]

theorem slice_full {g : Graph} (hg : g.n ≠ 0) (t : ℝ) :
    ∀ᵐ y ∂volume, level g (face (plane 0 t) y) ≠ 0 := by
  obtain ⟨i,hi⟩ := Fin.exists_succ_eq.mpr hg
  apply (measure_zero_iff_ae_nmem (s := {y | level g (face (plane 0 t) y) = 0})).mp
  have h : Continuous (fun y => level g (face (plane 0 t) y)) :=
    (level_smooth g).continuous.comp (face_cont _)
  apply null_by_fibres i (isClosed_eq h continuous_const).measurableSet
  intro v
  simp only [mem_setOf,level,←hi,face,plane,ins_zero_succ,ins_self,project_slice,
    sub_eq_zero,setOf_eq_eq_singleton]
  exact countable_singleton _

variable {I : Type} {p : Flow.Mesh I} {w : Wall} {ws : List Wall} {t : ℝ}

theorem slice_near (hp : Spatial p) (t s : ℝ) :
    ∀ᵐ y ∂volume, near (plane 0 t) s p y = select p (face (plane 0 t) y) := by
  induction p with
  | leaf => exact Filter.Eventually.of_forall fun _ => rfl
  | split g l r hl hr =>
    rw [Spatial] at hp
    filter_upwards [hl hp.2.1,hr hp.2.2,slice_full hp.1 t] with y hy hz ha
    simp only [near,select,look,if_neg ha,hy,hz]

theorem slice_visible (hw : w.g = plane 0 t) (hs : SpatialWalls ws) :
    ∀ᵐ y ∂volume, y ∈ visible w ws ↔ face (plane 0 t) y ∈ cell ws := by
  induction ws with
  | nil => exact Filter.Eventually.of_forall fun _ => Iff.rfl
  | cons b bs ih =>
    obtain ⟨hb,hs⟩ := spatial_cons.mp hs
    filter_upwards [ih hs,slice_full hb t] with y hy ha
    simp only [visible,cell,mem_inter_iff,hy,Control.inclusion,mem_setOf,look,hw,if_neg ha,
      site,side]
    rcases b.sign with he|he
    · simp [he]
    norm_num [he]
    exact fun _ => ⟨fun h => lt_of_le_of_ne h ha,fun h => h.le⟩

theorem slice_integral (hp : Spatial p) (hw : w.g = plane 0 t) (hs : SpatialWalls ws)
    (C : Flow.State I → Current) :
    slice p C ws w = ∫ y, (cell ws).indicator (readout p C 0) (face (plane 0 t) y) := by
  apply integral_congr_ae
  filter_upwards [slice_near hp t w.s,slice_visible hw hs] with y hn hv
  by_cases h : y ∈ visible w ws
  · rw [indicator_of_mem h,indicator_of_mem (hv.mp h),hw,hn]
    rfl
  rw [indicator_of_not_mem h,indicator_of_not_mem (mt hv.mpr h)]

variable (c : Vec)

theorem pull_slice (t : ℝ) (y : Vec) :
    pull c (face (plane 0 t) y) = face (plane 0 t) (y - t • c) := by
  funext k
  cases k using Fin.cases
  · simp only [pull_time,face,plane,ins_self]
  simp only [pull_space,face,plane,ins_self,ins_zero_succ,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    mul_comm]

theorem slice_mesh {C D : Flow.State I → Current}
    (hp : Spatial p) (h : ∀ m, D (state c m) = carry c (C m))
    (hw : w.g = plane 0 t) (hs : SpatialWalls ws) :
    slice (mesh c p) D (walls c ws) w = slice p C ws w := by
  rw [slice_integral (spatial_mesh c hp) hw (spatial_walls c hs),slice_integral hp hw hs,
    cell_walls c hs,readout_mesh c hp h,carry_time,restrict_pull]
  simp only [Function.comp_apply,pull_slice]
  have hm := measurePreserving_sub_right volume (t • c)
  exact hm.integral_comp (hm.measurable.measurableEmbedding fun _ _ h => sub_left_inj.mp h)
    (fun y => (cell ws).indicator (readout p C 0) (face (plane 0 t) y))

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.ins_zero_succ
#print axioms Kasumi.Impact.Atlas.Boost.project_slice
#print axioms Kasumi.Impact.Atlas.Boost.slice_full
#print axioms Kasumi.Impact.Atlas.Boost.slice_near
#print axioms Kasumi.Impact.Atlas.Boost.slice_visible
#print axioms Kasumi.Impact.Atlas.Boost.slice_integral
#print axioms Kasumi.Impact.Atlas.Boost.pull_slice
#print axioms Kasumi.Impact.Atlas.Boost.slice_mesh
