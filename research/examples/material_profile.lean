import material_tent

/-! Triangular material placement on the solid and the two fluid layers.
Only the two scalar derivatives enter the three-dimensional gradient. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open Set MeasureTheory Filter
open scoped Topology

def height (z : ℝ) := if z ≤ 0 then z else z/3

def place (w : ℝ → ℝ) (X : Vec) : Vec :=
  ![6*X 0,X 1+w (X 2),height (X 2)]

def slabF (z s : ℝ) : Mat :=
  if z < 0 then axial 6 1 s else ![![6,0,0],![0,1,s],![0,0,1/3]]

theorem height_continuous : Continuous height :=
  Continuous.if_le continuous_id (continuous_id.div_const 3)
    continuous_id continuous_const (fun x he => by simp [show x = 0 from he])

theorem place_continuous {w : ℝ → ℝ} (hw : Continuous w) : Continuous (place w) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const.mul (continuous_apply _)
  · exact (continuous_apply _).add (hw.comp (continuous_apply _))
  · exact height_continuous.comp (continuous_apply _)

theorem height_bijective : Function.Bijective height := by
  constructor
  · intro x y h
    unfold height at h
    split_ifs at h <;> linarith
  · intro y
    by_cases hy : y ≤ 0
    · exact ⟨y,if_pos hy⟩
    · exact ⟨3*y,by rw [height,if_neg (by linarith)]; ring⟩

theorem place_bijective (w : ℝ → ℝ) : Function.Bijective (place w) := by
  constructor
  · intro X Y h
    have hz : X 2 = Y 2 := height_bijective.1 (congrFun h 2)
    have hy : X 1 + w (X 2) = Y 1 + w (Y 2) := congrFun h 1
    have hx : 6 * X 0 = 6 * Y 0 := congrFun h 0
    rw [hz] at hy
    funext i
    fin_cases i
    · exact mul_left_cancel₀ (by norm_num : (6:ℝ) ≠ 0) hx
    · exact add_right_cancel hy
    · exact hz
  · intro Y
    obtain ⟨z,hz⟩ := height_bijective.2 (Y 2)
    refine ⟨![Y 0/6,Y 1-w z,z],?_⟩
    funext i
    fin_cases i
    · change 6 * (Y 0/6) = Y 0
      ring
    · exact sub_add_cancel _ _
    · exact hz

theorem height_derivative {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt height (if z < 0 then 1 else 1/3) z := by
  rcases lt_or_gt_of_ne hz with hs|hs
  · rw [if_pos hs]
    apply (hasDerivAt_id' z).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hs] with y hy using if_pos hy.le
  · rw [if_neg (not_lt.mpr hs.le)]
    apply ((hasDerivAt_id' z).div_const 3).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with y hy using if_neg (not_le.mpr hy)

theorem place_gradient {w : ℝ → ℝ} {X : Vec} {s : ℝ} (hz : X 2 ≠ 0)
    (hw : HasDerivAt w s (X 2)) (i j : Axis) :
    fderiv ℝ (place w) X (Pi.single j 1) i = slabF (X 2) s i j := by
  have hx := (hasFDerivAt_apply (𝕜 := ℝ) 0 X).const_smul (6:ℝ)
  have hy := (hasFDerivAt_apply (𝕜 := ℝ) 1 X).add
    (hw.comp_hasFDerivAt X (hasFDerivAt_apply 2 X))
  have hh := (height_derivative hz).comp_hasFDerivAt X (hasFDerivAt_apply (𝕜 := ℝ) 2 X)
  simp only [Function.comp_def] at hy hh
  have hf (k : Axis) : DifferentiableAt ℝ (fun Y => place w Y k) X := by
    fin_cases k
    · exact hx.differentiableAt
    · exact hy.differentiableAt
    · exact hh.differentiableAt
  have hg := fderiv_pi (φ := fun k Y => place w Y k) hf
  change fderiv ℝ (fun Y k => place w Y k) X _ i = _
  rw [hg,ContinuousLinearMap.pi_apply]
  fin_cases i
  · change fderiv ℝ (fun Y : Vec => (6:ℝ) • Y 0) X _ = _
    rw [hx.fderiv]
    fin_cases j <;> simp [slabF,axial,Pi.single_apply] <;> split <;> rfl
  · change fderiv ℝ (fun Y : Vec => Y 1 + w (Y 2)) X _ = _
    rw [hy.fderiv]
    fin_cases j <;> simp [slabF,axial,Pi.single_apply] <;> split <;> rfl
  · change fderiv ℝ (fun Y : Vec => height (Y 2)) X _ = _
    rw [hh.fderiv]
    by_cases hs : X 2 < 0
    · fin_cases j <;> simp [slabF,hs,axial,Pi.single_apply]
    · fin_cases j <;> simp [slabF,hs,Pi.single_apply]

theorem lift_ae {P : ℝ → Prop} (hp : ∀ᵐ z : ℝ, P z) : ∀ᵐ X : Vec, P (X 2) := by
  have he : Tendsto (fun X : Vec => X 2) (ae volume) (ae volume) :=
    Measure.tendsto_eval_ae_ae (μ := fun _ : Axis => (volume : Measure ℝ)) (i := 2)
  exact he.eventually hp

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.height_continuous
#print axioms Kasumi.FreeBoundary.Material.place_continuous
#print axioms Kasumi.FreeBoundary.Material.height_bijective
#print axioms Kasumi.FreeBoundary.Material.place_bijective
#print axioms Kasumi.FreeBoundary.Material.height_derivative
#print axioms Kasumi.FreeBoundary.Material.place_gradient
#print axioms Kasumi.FreeBoundary.Material.lift_ae
