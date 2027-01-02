import medium_mixed_reduce

/-! Longitudinal strain and shear in a lake with independent transverse
fluid displacements. The deformation determinant varies with the label. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled MeasureTheory
open scoped RealInnerProductSpace

def axialL : Kernel Duo where
  e i x :=
    if i = 0 then ((x 0)^2/2) • vec2 1 0
    else if i = 1 then profile (x 0) • vec2 0 1 else 0
  smooth i := by
    fin_cases i
    · exact (((contDiff_apply ℝ ℝ (0 : Axis)).pow 2).div_const 2).smul contDiff_const
    · exact (profile_smooth.comp (contDiff_apply ℝ ℝ (0 : Axis))).smul contDiff_const
    · exact contDiff_const

def swellL : Kernel Ocean where
  e i x :=
    if i = 0 then ((x 0)^2/2) • oceanMode 0
    else if i = 1 then profile (x 0) • oceanMode 1 else ribbon (x 0)
  smooth i := by
    fin_cases i
    · exact (((contDiff_apply ℝ ℝ (0 : Axis)).pow 2).div_const 2).smul contDiff_const
    · exact (profile_smooth.comp (contDiff_apply ℝ ℝ (0 : Axis))).smul contDiff_const
    · have h : ContDiff ℝ 2 ribbon := ribbon_smooth.of_le (by decide)
      exact h.comp (contDiff_apply ℝ ℝ (0 : Axis))

theorem axial_value (a : Duo) (x : Vec) :
    displ axialL a x = ![a 0 * (x 0)^2/2,a 1 * profile (x 0),0] := by
  funext i
  fin_cases i <;> simp [displ,axialL,real_inner_smul_left,vec2_work,vec2_zero,vec2_one]
  ring

theorem swell_value (q : Ocean) (x : Vec) :
    displ swellL q x =
      ![streamPick q 0 * (x 0)^2/2,streamPick q 1 * profile (x 0),⟪ribbon (x 0),q⟫] := by
  funext i
  fin_cases i <;> simp [displ,swellL,real_inner_smul_left,ocean_read,stream_pick_apply] <;> ring

theorem swell_solid (q : Ocean) (x : Vec) (hx : x 0 < 0) :
    displ swellL q x = displ axialL (streamPick q) x := by
  rw [axial_value,swell_value,ribbon_nonpos hx.le,inner_zero_left]

theorem swell_unit (a : Duo) (x : Vec) :
    displ swellL (streamEmbed a) x = displ axialL a x := by
  rw [axial_value,swell_value,stream_pick_embed,ribbon_orthogonal _ _ (stream_embed_tail a)]

theorem swell_mass (a : Duo) (q : Ocean) :
    ordinary swellL lake (streamEmbed a) q = ordinary axialL lake a (streamPick q) := by
  rw [ordinary_integral,ordinary_integral]
  apply integral_congr_ae
  filter_upwards with x
  rw [swell_unit]
  simp [Fin.sum_univ_three,swell_value,axial_value]

theorem axial_visible : Visible axialL lake := by
  intro a ha
  have he := ha (Benchmark.point 1 0) (Benchmark.label (by norm_num) (by norm_num))
  rw [axial_value] at he
  have h₀ := congrFun he 0
  have h₁ := congrFun he 1
  norm_num [Benchmark.point,profile] at h₀ h₁
  ext i
  fin_cases i <;> simp <;> linarith only [h₀,h₁]

theorem swell_visible : Visible swellL lake := by
  intro q hq
  have hd : streamPick q = 0 := by
    apply axial_visible
    intro x hx
    have he := hq x hx
    rw [swell_value] at he
    rw [axial_value]
    funext i
    fin_cases i
    · exact congrFun he 0
    · exact congrFun he 1
    · rfl
  apply stream_visible
  intro x hx
  funext i
  fin_cases i
  · simp [displ,streamL]
  · erw [stream_vertical,hd]
    simp [duo_value]
  · exact congrFun (hq x hx) 2

/-- All rows vary only along the first reference axis. Only the axial
component enters the determinant, even where the transverse motion is active. -/
theorem axial_determinant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Kernel H) (q : H) (a : ℝ)
    (hf : ∀ x : Vec, displ L q x 0 = a * (x 0)^2/2)
    (hs : ∀ x y : Vec, x 0 = y 0 → displ L q x = displ L q y) (x : Vec) :
    vol L q x = 1 + a * x 0 := by
  have hd (i j : Axis) : HasDerivAt
      (fun t : ℝ => displ L q (x + t • (Pi.single j 1 : Vec)) i) (grad L q x i j) 0 := by
    let v := (Pi.single j 1 : Vec)
    have hv : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
    have he := ((L.smooth i).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 hv
    simpa [v,displ,grad,basis] using he.inner ℝ (hasDerivAt_const (0 : ℝ) q)
  have hz (i j : Axis) (hne : 0 ≠ j) : grad L q x i j = 0 := by
    have he : (fun t : ℝ => displ L q (x + t • (Pi.single j 1 : Vec)) i) =
        fun _ : ℝ => displ L q x i := by
      funext t
      exact congrFun (hs _ _ (by simp [Pi.single_apply,hne])) i
    have hi := hd i j
    rw [he] at hi
    exact hi.unique (hasDerivAt_const _ _)
  have hg : grad L q x 0 0 = a * x 0 := by
    have he := hd 0 0
    simp only [hf,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one] at he
    apply he.unique
    convert (((((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).pow 2).const_mul a).div_const 2) using 1
    norm_num
    ring
  simp (disch := decide) [vol,jac,Matrix.det_fin_three,matrix,eye,hz,hg]

theorem axial_volume (a : Duo) (x : Vec) : vol axialL a x = 1 + a 0 * x 0 := by
  apply axial_determinant axialL a (a 0) _ _ x
  · intro y
    rw [axial_value]
    rfl
  · intro y z h
    rw [axial_value,axial_value,h]

theorem swell_volume (q : Ocean) (x : Vec) : vol swellL q x = 1 + streamPick q 0 * x 0 := by
  apply axial_determinant swellL q (streamPick q 0) _ _ x
  · intro y
    rw [swell_value]
    rfl
  · intro y z h
    rw [swell_value,swell_value,h]

theorem swell_injective (q : Ocean) (h : |streamPick q 0| < 1) :
    Set.InjOn (place swellL q) lake.region := by
  intro x hx y hy he
  have bound (z : Vec) (hz : z ∈ lake.region) : |z 0| ≤ 1 := by
    change z ∈ Metric.closedBall (0 : Vec) 1 at hz
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one] at hz
    exact (Real.norm_eq_abs _).symm.le.trans (hz 0)
  have pos (z : Vec) (hz : z ∈ lake.region) : -1 < streamPick q 0 * z 0 := by
    apply (abs_lt.mp (show |streamPick q 0 * z 0| < 1 from ?_)).1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (bound _ hz)).trans_lt h
  have hi : x 0 = y 0 := by
    have hh := congrFun he 0
    simp [place,swell_value] at hh
    have hp : 0 < 1 + streamPick q 0 * (x 0 + y 0)/2 := by
      linarith only [pos x hx,pos y hy]
    have hz : (x 0 - y 0) * (1 + streamPick q 0 * (x 0 + y 0)/2) = 0 := by
      linear_combination hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')
  rw [place,place,swell_value,swell_value,hi] at he
  exact add_right_cancel he

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.axial_value
#print axioms Kasumi.FreeBoundary.Medium.swell_value
#print axioms Kasumi.FreeBoundary.Medium.swell_solid
#print axioms Kasumi.FreeBoundary.Medium.swell_unit
#print axioms Kasumi.FreeBoundary.Medium.swell_mass
#print axioms Kasumi.FreeBoundary.Medium.axial_visible
#print axioms Kasumi.FreeBoundary.Medium.swell_visible
#print axioms Kasumi.FreeBoundary.Medium.axial_determinant
#print axioms Kasumi.FreeBoundary.Medium.axial_volume
#print axioms Kasumi.FreeBoundary.Medium.swell_volume
#print axioms Kasumi.FreeBoundary.Medium.swell_injective
