import free_transport

/-! Two independent expansions in translated frames under the prescribed
pressure laws, with non-interpenetration. Touch is allowed. There is no
contact force or post-impact law in this problem. -/
noncomputable section
namespace Kasumi.FreeBoundary.Contact
open Coupled Set Metric
open scoped Pointwise NNReal

variable {A B : Body} {a b : Vec} {m n : Motion} {T t : ℝ}

/-- The region occupied in the common world frame, using a fixed origin. -/
def occupied (A : Body) (a : Vec) (m : Motion) (t : ℝ) : Set Vec :=
  a +ᵥ (m.pos t '' A.region)

structure Pair (A B : Body) (a b : Vec) (m n : Motion) (T : ℝ) : Prop where
  first : m.Solution A 1 T
  second : n.Solution B 1 T
  separate : ∀ t ∈ Icc 0 T, Disjoint (interior (occupied A a m t)) (interior (occupied B b n t))

theorem scale_pos (ht : 0 ≤ t) : 0 < dilation 1 t := by
  simp only [dilation,one_mul]
  exact add_pos_of_pos_of_nonneg one_pos ht

theorem interior_world (h : m.Solution A 1 T) (ht : t ∈ Icc 0 T) (a : Vec) :
    interior (occupied A a m t) = (fun x => a + (1+t) • x) '' interior A.region := by
  rw [occupied,h.image ht (scale_pos ht.1) Subset.rfl]
  have hn : 1 + t ≠ 0 := (add_pos_of_pos_of_nonneg one_pos ht.1).ne'
  simp only [dilation,one_mul]
  change interior ((fun y : Vec => a+y) '' ((fun x : Vec => (1+t) • x) '' A.region)) = _
  rw [image_image]
  exact (((Homeomorph.smulOfNeZero (α := Vec) _ hn).trans
    (Homeomorph.addLeft a)).image_interior A.region).symm

theorem disjoint_iff (h : m.Solution A 1 T) (k : n.Solution B 1 T) (ht : t ∈ Icc 0 T) :
    Disjoint (interior (occupied A a m t)) (interior (occupied B b n t)) ↔
      b - a ∉ (1+t) • (interior A.region - interior B.region) := by
  rw [interior_world h ht,interior_world k ht,Set.disjoint_iff_forall_ne]
  constructor
  · intro hd he
    obtain ⟨v,hv,he⟩ := Set.mem_smul_set.mp he
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_sub.mp hv
    apply hd (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    rw [smul_sub,sub_eq_sub_iff_add_eq_add] at he
    simpa only [add_comm a,add_comm b] using he
  · rintro hn _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    apply hn
    refine Set.mem_smul_set.mpr ⟨x-y,Set.mem_sub.mpr ⟨x,hx,y,hy,rfl⟩,?_⟩
    rw [smul_sub,sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm a,add_comm b] using he

/-- A static exclusion test in terms of the difference of the two initial
interiors, valid for arbitrary compact regular closed outer geometries. -/
theorem pair_iff :
    (∃ m n, Pair A B a b m n T) ↔
      b - a ∉ Icc (1:ℝ) (1+T) • (interior A.region - interior B.region) := by
  constructor
  · rintro ⟨m,n,h⟩ he
    obtain ⟨r,hr,v,hv,he⟩ := Set.mem_smul.mp he
    obtain ⟨lo,hi⟩ := hr
    have ht : r - 1 ∈ Icc 0 T := ⟨by linarith,by linarith⟩
    apply (disjoint_iff h.first h.second ht).mp (h.separate _ ht)
    exact Set.mem_smul_set.mpr ⟨v,hv,by rw [show 1+(r-1)=r by ring,he]⟩
  · intro hn
    have h (U : Body) := radial_solution U 1 T (fun _ ht => scale_pos ht.1)
    refine ⟨_,_,h A,h B,fun t ht => (disjoint_iff (h A) (h B) ht).mpr ?_⟩
    intro he
    obtain ⟨v,hv,he⟩ := Set.mem_smul_set.mp he
    exact hn (Set.mem_smul.mpr ⟨1+t,⟨le_add_of_nonneg_right ht.1,add_le_add_left ht.2 _⟩,v,hv,he⟩)

/-- The sup norm on Vec makes this cube [-1,1]³. The two measurable
masks are unrestricted. We use positive shear modulus and pressure. -/
def cube (water object : Set Vec) (hw : MeasurableSet water)
    (ho : MeasurableSet object) : Body where
  region := closedBall (0 : Vec) 1
  compact := isCompact_closedBall _ _
  full := by rw [interior_closedBall _ one_ne_zero,closure_ball _ one_ne_zero]
  water := water
  object := object
  wet := hw
  hard := ho
  liquidExtra := 1
  solidExtra := 2
  rigidity := 1
  pressure := 1
  positive := one_pos

theorem cube_world (h : m.Solution A 1 T) (hA : A.region = closedBall 0 1)
    (ht : t ∈ Icc 0 T) (a : Vec) : occupied A a m t = closedBall a (1+t) := by
  rw [occupied,h.image ht (scale_pos ht.1) Subset.rfl,hA,
    smul_closedBall' (scale_pos ht.1).ne',Real.norm_of_nonneg (scale_pos ht.1).le,
    smul_zero,mul_one,vadd_closedBall]
  change closedBall (a + 0) (dilation 1 t) = _
  simp [dilation]

theorem cube_overlap (h : m.Solution A 1 T) (k : n.Solution B 1 T)
    (hA : A.region = closedBall 0 1) (hB : B.region = closedBall 0 1)
    (ht : t ∈ Icc 0 T) (hd : dist a b < 2*(1+t)) :
    midpoint ℝ a b ∈ interior (occupied A a m t) ∩ interior (occupied B b n t) := by
  have hn := (add_pos_of_pos_of_nonneg one_pos ht.1).ne'
  rw [cube_world h hA ht,cube_world k hB ht,interior_closedBall _ hn,interior_closedBall _ hn,
    mem_inter_iff,mem_ball,mem_ball,dist_midpoint_left,dist_midpoint_right]
  norm_num
  linarith

theorem cube_pair_iff (hA : A.region = closedBall 0 1) (hB : B.region = closedBall 0 1)
    (hT : 0 ≤ T) : (∃ m n, Pair A B a b m n T) ↔ 2*(1+T) ≤ dist a b := by
  constructor
  · rintro ⟨m,n,h⟩
    by_contra! hd
    have ht := right_mem_Icc.mpr hT
    have hi := cube_overlap h.first h.second hA hB ht hd
    exact disjoint_left.mp (h.separate T ht) hi.1 hi.2
  · intro hd
    have h (U : Body) := radial_solution U 1 T (fun _ ht => scale_pos ht.1)
    refine ⟨_,_,h A,h B,?_⟩
    intro t ht
    have hn := (add_pos_of_pos_of_nonneg one_pos ht.1).ne'
    rw [cube_world (h A) hA ht,cube_world (h B) hB ht,interior_closedBall _ hn,interior_closedBall _ hn]
    exact ball_disjoint_ball (by linarith [ht.2])

theorem cube_before (h : m.Solution A 1 T) (k : n.Solution B 1 T)
    (hA : A.region = closedBall 0 1) (hB : B.region = closedBall 0 1)
    (ht : t ∈ Icc 0 T) (hd : 2*(1+t) < dist a b) :
    Disjoint (occupied A a m t) (occupied B b n t) := by
  rw [cube_world h hA ht,cube_world k hB ht]
  exact closedBall_disjoint_closedBall (by linarith)

theorem cube_touch (h : m.Solution A 1 T) (k : n.Solution B 1 T)
    (hA : A.region = closedBall 0 1) (hB : B.region = closedBall 0 1)
    (ht : t ∈ Icc 0 T) (hd : 2*(1+t) = dist a b) :
    midpoint ℝ a b ∈ frontier (occupied A a m t) ∩ frontier (occupied B b n t) := by
  have hn := (add_pos_of_pos_of_nonneg one_pos ht.1).ne'
  rw [cube_world h hA ht,cube_world k hB ht,frontier_closedBall _ hn,frontier_closedBall _ hn,
    mem_inter_iff,mem_sphere,mem_sphere,dist_midpoint_left,dist_midpoint_right]
  norm_num
  linarith

def offset : Vec := (4 : ℝ) • (Pi.single 0 1 : Vec)

theorem offset_distance : dist 0 offset = 4 := by
  rw [dist_zero_left,offset,norm_smul,Pi.norm_single]
  norm_num

/-- The pressure p/(1+t)^6 stays finite. Interpenetration, not vanishing
Jacobian, is the obstruction to continuation of the two independent laws. -/
theorem first_contact (hA : A.region = closedBall 0 1) (hB : B.region = closedBall 0 1)
    (hT : 0 ≤ T) : (∃ m n, Pair A B 0 offset m n T) ↔ T ≤ 1 := by
  rw [cube_pair_iff hA hB hT,offset_distance]
  constructor <;> intro h <;> linarith

theorem cube_example {w s : Set Vec} (hw : MeasurableSet w) (hs : MeasurableSet s) :
    ∃ m n, Pair (cube w s hw hs) (cube w s hw hs) 0 offset m n 1 ∧
      (∀ t ∈ Ico (0:ℝ) 1, Disjoint (occupied (cube w s hw hs) 0 m t)
        (occupied (cube w s hw hs) offset n t)) ∧
      midpoint ℝ 0 offset ∈ frontier (occupied (cube w s hw hs) 0 m 1) ∩
        frontier (occupied (cube w s hw hs) offset n 1) := by
  have hu : (cube w s hw hs).region = closedBall 0 1 := rfl
  obtain ⟨m,n,h⟩ := (first_contact hu hu zero_le_one).mpr le_rfl
  refine ⟨m,n,h,fun t ht => ?_,?_⟩
  · exact cube_before h.first h.second hu hu ⟨ht.1,ht.2.le⟩
      (by rw [offset_distance]; linarith [ht.2])
  · exact cube_touch h.first h.second hu hu (right_mem_Icc.mpr zero_le_one)
      (by rw [offset_distance]; norm_num)

end Kasumi.FreeBoundary.Contact
end
#print axioms Kasumi.FreeBoundary.Contact.scale_pos
#print axioms Kasumi.FreeBoundary.Contact.interior_world
#print axioms Kasumi.FreeBoundary.Contact.disjoint_iff
#print axioms Kasumi.FreeBoundary.Contact.pair_iff
#print axioms Kasumi.FreeBoundary.Contact.cube_world
#print axioms Kasumi.FreeBoundary.Contact.cube_overlap
#print axioms Kasumi.FreeBoundary.Contact.cube_pair_iff
#print axioms Kasumi.FreeBoundary.Contact.cube_before
#print axioms Kasumi.FreeBoundary.Contact.cube_touch
#print axioms Kasumi.FreeBoundary.Contact.offset_distance
#print axioms Kasumi.FreeBoundary.Contact.first_contact
#print axioms Kasumi.FreeBoundary.Contact.cube_example
