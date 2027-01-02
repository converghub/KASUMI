import medium_mixed_motion
import medium_ribbon_gradient

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

def slopeError (N : ℕ) := 32 * (1/2 : ℝ)^(N*(N+1))

theorem slope_unit (p : Vec) : |grad streamL streamAll p 2 0| ≤ 32 := by
  simpa [streamCut,grad] using stream_cut_gradient p 0

theorem slope_interval {h k r : ℝ} (he : |h-k| ≤ r) (N : ℕ) (p : Vec) :
    |h * grad streamL streamAll p 2 0 - k * grad streamL (streamCut N) p 2 0| ≤
      32*r + |k| * slopeError N := by
  let a := grad streamL streamAll p 2 0
  let b := grad streamL (streamCut N) p 2 0
  change |h*a-k*b| ≤ _
  rw [show h*a-k*b = (h-k)*a+k*(a-b) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,mul_comm (32:ℝ)]
  exact add_le_add (mul_le_mul he (slope_unit p) (abs_nonneg _) ((abs_nonneg _).trans he))
    (mul_le_mul_of_nonneg_left (stream_cut_gradient p N) (abs_nonneg _))

theorem axis_grad {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Kernel H) (q : H) (p : Vec) (i j : Axis) :
    grad L q p i j = fderiv ℝ (fun x => displ L q x i) p (Pi.single j 1) := by
  have h := (L.smooth i).differentiable (by norm_num) p
  unfold displ
  rw [fderiv_inner_apply ℝ h (differentiableAt_const _)]
  simp [grad,basis]

theorem tail_matrix (p : Vec) (u : Ocean) (i j : Axis) :
    grad streamL u p i j =
    if i = 1 ∧ j = 0 then 2 * p 0 * streamPick u 1 else
      if i = 2 ∧ j = 0 then grad streamL u p 2 0 else 0 := by
  fin_cases i
  · change grad streamL u p 0 j = _
    rw [grad,triangular_basis streamL stream_triangular p (Fin.zero_le _),inner_zero_left]
    simp
  · have e : (fun x => displ streamL u x 1) = fun x => displ duoKernel (streamPick u) x 1 :=
      funext (stream_vertical u)
    change grad streamL u p 1 j = _
    rw [axis_grad,e,← axis_grad,duo_simple _ p 1 j]
    simp
  · have hf : grad streamL u p 2 1 = 0 := by
      let π₀ := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Axis => ℝ) 0
      have hd := (ribbon_smooth.differentiable (by simp) (p 0)).hasFDerivAt.comp p π₀.hasFDerivAt
      change ⟪fderiv ℝ (ribbon ∘ π₀) p (Pi.single (1 : Axis) 1),u⟫ = 0
      rw [hd.fderiv]
      simp [π₀,Pi.single_apply]
    fin_cases j
    · simp
    · exact hf
    · exact (congrArg (fun w => ⟪w,u⟫)
        (triangular_basis streamL stream_triangular p (le_refl 2))).trans (inner_zero_left _)

theorem pack_slope (a : Duo) (k : ℝ) (p : Vec) (u : Ocean) :
    grad streamL (streamEmbed a + k • u) p 2 0 = k * grad streamL u p 2 0 := by
  have ha : grad streamL (streamEmbed a) p 2 0 = 0 := by
    rw [← grad_displ,funext (stream_unit a),grad_displ,duo_simple a p 2 0]
    rfl
  unfold grad at *
  rw [inner_add_right,real_inner_smul_right,ha,zero_add]

/-- All components of the displacement and its spatial gradient. Use
the same statement on velocity coordinates for the velocity field. -/
theorem mixed_errors {q a : Duo} {h k r s e : ℝ}
    (hr : |q 0-a 0| ≤ r) (hs : |q 1-a 1| ≤ s) (he : |h-k| ≤ e)
    (N : ℕ) {p : Vec} (hp : p ∈ lake.region) (i j : Axis) :
    let z := streamEmbed a + k • streamCut N
    |displ streamL (packOcean q h) p i - displ streamL z p i| ≤
        max (r+2*s) (e+|k| * tailError N) ∧
      |grad streamL (packOcean q h) p i j - grad streamL z p i j| ≤
        max (2*s) (32*e+|k| * slopeError N) := by
  let z := streamEmbed a + k • streamCut N
  have hz : streamPick z = a := by simp [z,stream_cut_pick,stream_pick_embed]
  change p ∈ Metric.closedBall (0 : Vec) 1 at hp
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one] at hp
  obtain ⟨d,g⟩ := all_heights hr hs (z:=p 0) (by simpa [Real.norm_eq_abs] using hp 0)
  dsimp only
  constructor
  · fin_cases i
    · have hp' : 0 ≤ r+2*s := (abs_nonneg _).trans d
      simpa [displ,streamL] using hp'.trans (le_max_left (r+2*s) (e+|k| * tailError N))
    · change |displ streamL (packOcean q h) p 1 - displ streamL z p 1| ≤ _
      rw [stream_vertical,stream_vertical,pack_pick,hz]
      simpa [duo_value] using d.trans (le_max_left (r+2*s) (e+|k| * tailError N))
    · change |displ streamL (packOcean q h) p 2 - displ streamL (streamEmbed a + k • streamCut N) p 2| ≤ _
      rw [tail_displ,stream_transverse,inner_add_right,real_inner_smul_right,
        ribbon_orthogonal _ _ (stream_embed_tail a),zero_add]
      exact (tail_interval he N _).trans (le_max_right _ _)
  · rw [tail_matrix p (packOcean q h) i j,tail_matrix p (streamEmbed a + k • streamCut N) i j,pack_pick]
    unfold z at hz
    rw [hz]
    split
    · exact g.trans (le_max_left _ _)
    · split
      · rw [packOcean,pack_slope,pack_slope]
        exact (slope_interval he N p).trans (le_max_right _ _)
      · rw [sub_zero,abs_zero]
        exact ((abs_nonneg _).trans g).trans (le_max_left _ _)

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.slope_unit
#print axioms Kasumi.FreeBoundary.Medium.slope_interval
#print axioms Kasumi.FreeBoundary.Medium.tail_matrix
#print axioms Kasumi.FreeBoundary.Medium.mixed_errors
#print axioms Kasumi.FreeBoundary.Medium.axis_grad
#print axioms Kasumi.FreeBoundary.Medium.pack_slope
