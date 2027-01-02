import medium_gc_homeo

/-! A placement may agree outside the reference body with a moving,
orientation-preserving frame. The determinant test remains confined to
the body. Only the spatial regularity of each frame is required. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Global
open Coupled Set Filter
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Exterior (L : Kernel H) (b : Body) where
  frame : H → (Vec ≃ₜ Vec)
  smooth : ∀ q, ContDiff ℝ 1 (frame q)
  positive : ∀ q x, 0 < (fderiv ℝ (frame q) x).det
  outside : ∀ (q : H) (x : Vec), x ∉ b.region → place L q x = frame q x

variable {L : Kernel H} {b : Body}

theorem exterior_agreement (h : Exterior L b) (q : H) {x : Vec} (hx : x ∉ interior b.region) :
    place L q x = h.frame q x := by
  have he : EqOn (place L q) (h.frame q) b.regionᶜ := fun y hy => h.outside q y hy
  have hc := he.closure (place_smooth L q).continuous (h.frame q).continuous
  rw [closure_compl] at hc
  exact hc hx

theorem exterior_deriv (h : Exterior L b) (q : H) {x : Vec} (hx : x ∉ interior b.region) :
    fderiv ℝ (place L q) x = fderiv ℝ (h.frame q) x := by
  have he : EqOn (fderiv ℝ (place L q)) (fderiv ℝ (h.frame q)) b.regionᶜ := by
    intro y hy
    have heq : place L q =ᶠ[𝓝 y] h.frame q := by
      filter_upwards [b.compact.isClosed.isOpen_compl.mem_nhds hy] with z hz
      exact h.outside q z hz
    exact heq.fderiv_eq
  have hc := he.closure ((place_smooth L q).continuous_fderiv (by norm_num))
    ((h.smooth q).continuous_fderiv le_rfl)
  rw [closure_compl] at hc
  exact hc hx

theorem exterior_boundary (h : Exterior L b) (q : H) {x : Vec} (hx : x ∉ interior b.region) :
    0 < vol L q x := by
  rw [← place_det,exterior_deriv h q hx]
  exact h.positive q x

variable {q : H}

theorem exterior_positive (h : Exterior L b) (hg : q ∈ Good L b.region) (x : Vec) :
    0 < vol L q x := by
  by_cases hx : x ∈ interior b.region
  · exact hg x (interior_subset hx)
  · exact exterior_boundary h q hx

theorem strict_of_positive (hp : ∀ x, 0 < vol L q x) (x : Vec) :
    ∃ A : Vec ≃L[ℝ] Vec, HasStrictFDerivAt (place L q) (A : Vec →L[ℝ] Vec) x := by
  have hd : (fderiv ℝ (place L q) x).det ≠ 0 := by
    rw [place_det]
    exact (hp x).ne'
  let A := ((fderiv ℝ (place L q) x).toLinearMap.equivOfDetNeZero hd).toContinuousLinearEquiv
  exact ⟨A,(place_smooth L q).hasStrictFDerivAt (by norm_num)⟩

theorem local_of_positive (hp : ∀ x, 0 < vol L q x) :
    IsLocalHomeomorph (place L q) := by
  intro x
  obtain ⟨A,hf⟩ := strict_of_positive hp x
  exact ⟨hf.toPartialHomeomorph (place L q),hf.mem_toPartialHomeomorph_source,rfl⟩

theorem exterior_bijective (h : Exterior L b) (hg : q ∈ Good L b.region) :
    Function.Bijective (place L q) := by
  apply ((h.frame q).symm.bijective.of_comp_iff' (place L q)).mp
  have hf := local_of_positive (exterior_positive h hg)
  apply bijective_of_fixed_exterior ((h.frame q).symm.isLocalHomeomorph.comp hf) b.compact
  intro x hx
  rw [Function.comp_apply,h.outside q x hx,(h.frame q).symm_apply_apply]
  rfl

/-- Global inversion is required only for admissible placements. -/
def InvertibleOnGood (L : Kernel H) (b : Body) : Prop :=
  ∀ q ∈ Good L b.region, Function.Bijective (place L q) ∧ ∀ p, 0 < vol L q p

theorem exterior_invertible (h : Exterior L b) : InvertibleOnGood L b :=
  fun _ hg => ⟨exterior_bijective h hg,exterior_positive h hg⟩

/-- A single material label tests the determinant of each affine placement.
Other amplitudes of the same kernel may even be singular. -/
theorem affine_invertible (hb : b.region.Nonempty)
    (h : ∀ q : H, ∃ (A : Vec →L[ℝ] Vec) (d : Vec), ∀ p, place L q p = A p + d) :
    InvertibleOnGood L b := by
  intro q hg
  obtain ⟨x,hx⟩ := hb
  obtain ⟨A,d,ha⟩ := h q
  have hv (p : Vec) : vol L q p = A.det := by
    rw [← place_det,funext ha,(A.hasFDerivAt.add_const d).fderiv]
  have hd := hg x hx
  rw [hv] at hd
  refine ⟨?_,fun p => by rw [hv]; exact hd⟩
  rw [funext ha]
  exact (Equiv.addRight d).bijective.comp (A.toLinearMap.equivOfDetNeZero hd.ne').bijective

def good_homeomorph (h : InvertibleOnGood L b) (hg : q ∈ Good L b.region) : Vec ≃ₜ Vec :=
  (Equiv.ofBijective (place L q) (h q hg).1).toHomeomorphOfContinuousOpen
    (place_smooth L q).continuous (local_of_positive (h q hg).2).isOpenMap

theorem good_inverse_smooth (h : InvertibleOnGood L b) (hg : q ∈ Good L b.region) :
    ContDiff ℝ 2 (good_homeomorph h hg).symm := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let e := (good_homeomorph h hg).toPartialHomeomorph
  obtain ⟨A,hA⟩ := strict_of_positive (h q hg).2 (e.symm y)
  exact e.contDiffAt_symm (f₀' := A) (a := y) (mem_univ _) hA.hasFDerivAt
    (place_smooth L q).contDiffAt

theorem good_interface (h : InvertibleOnGood L b) (hg : q ∈ Good L b.region)
    (A D : Set Vec) :
    frontier (place L q '' A) ∩ frontier (place L q '' D) =
      place L q '' (frontier A ∩ frontier D) := by
  have hf (U : Set Vec) : frontier (place L q '' U) = place L q '' frontier U :=
    ((good_homeomorph h hg).image_frontier U).symm
  rw [hf,hf,image_inter (h q hg).1.1]

def exterior_homeomorph (h : Exterior L b) (hg : q ∈ Good L b.region) : Vec ≃ₜ Vec :=
  good_homeomorph (exterior_invertible h) hg

theorem exterior_inverse_smooth (h : Exterior L b) (hg : q ∈ Good L b.region) :
    ContDiff ℝ 2 (exterior_homeomorph h hg).symm :=
  good_inverse_smooth (exterior_invertible h) hg

theorem exterior_frontier (h : Exterior L b) (hg : q ∈ Good L b.region) (A : Set Vec) :
    frontier (place L q '' A) = place L q '' frontier A :=
  ((exterior_homeomorph h hg).image_frontier A).symm

theorem exterior_interface (h : Exterior L b) (hg : q ∈ Good L b.region) (A D : Set Vec) :
    frontier (place L q '' A) ∩ frontier (place L q '' D) =
      place L q '' (frontier A ∩ frontier D) :=
  good_interface (exterior_invertible h) hg A D

/-- The frame prescribes the occupied region, even when the interior
motion and the transport of internal interfaces are nonlinear. -/
theorem exterior_region (h : Exterior L b) (hg : q ∈ Good L b.region) :
    place L q '' b.region = h.frame q '' b.region := by
  have he : place L q '' b.regionᶜ = h.frame q '' b.regionᶜ := image_congr (h.outside q)
  rw [image_compl_eq (exterior_bijective h hg),image_compl_eq (h.frame q).bijective] at he
  exact compl_injective he

def exterior_translation (d : H → Vec)
    (h : ∀ q x, x ∉ b.region → place L q x = x + d q) : Exterior L b where
  frame q := Homeomorph.addRight (d q)
  smooth _ := contDiff_id.add contDiff_const
  positive q x := by
    change 0 < (fderiv ℝ (fun y : Vec => id y + d q) x).det
    rw [fderiv_add_const,fderiv_id]
    exact lt_of_lt_of_eq zero_lt_one LinearMap.det_id.symm
  outside := h

def exterior_anchored (h : Anchored L b) : Exterior L b :=
  exterior_translation (fun _ => 0) fun q x hx => by rw [h q x hx,add_zero]

end Kasumi.FreeBoundary.Medium.Global
end
#print axioms Kasumi.FreeBoundary.Medium.Global.exterior_agreement
#print axioms Kasumi.FreeBoundary.Medium.Global.exterior_deriv
#print axioms Kasumi.FreeBoundary.Medium.Global.exterior_boundary
#print axioms Kasumi.FreeBoundary.Medium.Global.exterior_positive
#print axioms Kasumi.FreeBoundary.Medium.Global.strict_of_positive
#print axioms Kasumi.FreeBoundary.Medium.Global.local_of_positive
#print axioms Kasumi.FreeBoundary.Medium.Global.exterior_bijective
#print axioms Kasumi.FreeBoundary.Medium.Global.exterior_invertible
#print axioms Kasumi.FreeBoundary.Medium.Global.affine_invertible
#print axioms Kasumi.FreeBoundary.Medium.Global.good_inverse_smooth
#print axioms Kasumi.FreeBoundary.Medium.Global.good_interface
#print axioms Kasumi.FreeBoundary.Medium.Global.exterior_inverse_smooth
#print axioms Kasumi.FreeBoundary.Medium.Global.exterior_frontier
#print axioms Kasumi.FreeBoundary.Medium.Global.exterior_interface
#print axioms Kasumi.FreeBoundary.Medium.Global.exterior_region
