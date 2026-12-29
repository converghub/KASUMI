import ImpactWedgeGeometry

/-! A coordinate graph in space-time. The time slot is allowed too, so that an
event can separate two subtrees with different spatial topologies. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

def ins {n : ℕ} (i : Fin (n+1)) (x : ℝ) (y : Fin n → ℝ) : Fin (n+1) → ℝ :=
  i.insertNth (α := fun _ => ℝ) x y

theorem ins_self {n : ℕ} (i : Fin (n+1)) (x : ℝ) (y : Fin n → ℝ) :
    ins i x y i = x :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) i x y

theorem ins_other {n : ℕ} (i : Fin (n+1)) (x : ℝ) (y : Fin n → ℝ) (j : Fin n) :
    ins i x y (i.succAbove j) = y j :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i x y j

theorem null_by_fibres {n : ℕ} (i : Fin (n+1)) {A : Set (Fin (n+1) → ℝ)}
    (ha : MeasurableSet A)
    (hc : ∀ y : Fin n → ℝ, {t : ℝ | ins i t y ∈ A}.Countable) :
    volume A = 0 := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have ep : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm _
  rw [←ep.measure_preimage_emb e.measurableEmbedding A]
  change volume.prod volume (e ⁻¹' A) = _
  rw [Measure.prod_apply_symm (e.measurable ha)]
  have hm (y : Fin n → ℝ) : volume ((fun x => (x,y)) ⁻¹' (e ⁻¹' A)) = 0 :=
    (hc y).measure_zero _
  simp only [hm,lintegral_zero]

structure Graph where
  n : Slot
  height : Vec → ℝ
  smooth : ContDiff ℝ 1 height

variable (g : Graph)

def project (n : Slot) (x : X) : Vec := fun j => x (n.succAbove j)
def level (x : X) := x g.n - g.height (project g.n x)
def face (y : Vec) : X := ins g.n (g.height y) y
def offset (y : Vec) (t : ℝ) : X := ins g.n (g.height y+t) y
def side (s : ℝ) : Set X := {x | 0 < s * level g x}

theorem project_smooth (k : Slot) : ContDiff ℝ 1 (project k) :=
  contDiff_pi.mpr fun j => contDiff_apply ℝ ℝ (k.succAbove j)

theorem level_smooth : ContDiff ℝ 1 (level g) :=
  (contDiff_apply ℝ ℝ g.n).sub (g.smooth.comp (project_smooth g.n))

theorem normal_cont (k : Slot) : Continuous (dx k (level g)) :=
  ((level_smooth g).continuous_fderiv le_rfl).clm_apply continuous_const

theorem project_ins (k : Slot) (x : ℝ) (y : Vec) : project k (ins k x y) = y :=
  funext (ins_other k x y)

theorem level_ins (x : ℝ) (y : Vec) : level g (ins g.n x y) = x - g.height y := by
  rw [level,ins_self,project_ins]

theorem level_face (y : Vec) : level g (face g y) = 0 := by
  rw [face,level_ins,sub_self]

theorem level_offset (y : Vec) (t : ℝ) : level g (offset g y t) = t := by
  rw [offset,level_ins,add_sub_cancel_left]

theorem face_cont : Continuous (face g) :=
  Continuous.finInsertNth (π := fun _ => ℝ) g.n g.smooth.continuous continuous_id

theorem offset_cont (y : Vec) : Continuous (offset g y) :=
  Continuous.finInsertNth (π := fun _ => ℝ) g.n (continuous_const.add continuous_id)
    continuous_const

theorem offset_zero (y : Vec) : offset g y 0 = face g y := by simp [offset,face]

theorem offset_ray (y : Vec) (t : ℝ) : offset g y t = ray g.n (face g y) t := by
  funext k
  by_cases he : k = g.n
  · subst k
    simp [ray,face,offset,ins_self,basis]
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq he
  subst k
  simp [ray,face,offset,ins_other,basis,Pi.single_apply,he]

theorem transverse (x : X) : dx g.n (level g) x = 1 := by
  have b (t : ℝ) : project g.n (ray g.n x t) = project g.n x := by
    ext j
    simp [project,ray,basis,Pi.single_apply,Fin.succAbove_ne]
  have h := along ((level_smooth g).differentiable le_rfl x) g.n
  have e (t : ℝ) : level g (ray g.n x t) = x g.n + t - g.height (project g.n x) := by
    rw [level,b]
    simp [ray,basis]
  simp only [e] at h
  exact h.unique (((hasDerivAt_id' _).const_add _).sub_const _)

theorem side_open (s : ℝ) : IsOpen (side g s) :=
  isOpen_lt continuous_const (continuous_const.mul (level_smooth g).continuous)

theorem full : ∀ᵐ x ∂volume, level g x ≠ 0 := by
  apply (measure_zero_iff_ae_nmem (s := {x | level g x = 0})).mp
  apply null_by_fibres g.n (isClosed_eq (level_smooth g).continuous continuous_const).measurableSet
  intro y
  simp only [mem_setOf_eq,level_ins,sub_eq_zero,setOf_eq_eq_singleton]
  exact countable_singleton _

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.ins_self
#print axioms Kasumi.Impact.Atlas.ins_other
#print axioms Kasumi.Impact.Atlas.null_by_fibres
#print axioms Kasumi.Impact.Atlas.project_smooth
#print axioms Kasumi.Impact.Atlas.level_smooth
#print axioms Kasumi.Impact.Atlas.normal_cont
#print axioms Kasumi.Impact.Atlas.project_ins
#print axioms Kasumi.Impact.Atlas.level_ins
#print axioms Kasumi.Impact.Atlas.level_face
#print axioms Kasumi.Impact.Atlas.level_offset
#print axioms Kasumi.Impact.Atlas.face_cont
#print axioms Kasumi.Impact.Atlas.offset_cont
#print axioms Kasumi.Impact.Atlas.offset_zero
#print axioms Kasumi.Impact.Atlas.offset_ray
#print axioms Kasumi.Impact.Atlas.transverse
#print axioms Kasumi.Impact.Atlas.side_open
#print axioms Kasumi.Impact.Atlas.full
