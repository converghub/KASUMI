import medium_gc_kernel
import medium_triangular

/-! At every selected label the displacement gradient is the local amplitude
times the full-rank matrix with diagonal 2 and all off-diagonal entries 1.
Thus the three axes couple in both directions, even for arbitrarily small
admissible deformations. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Global
open Coupled Set Filter
open scoped RealInnerProductSpace Topology

variable {n : ℕ} {b : Body} (p : Patches b n)

def coupledRow (i : Axis) : Vec →L[ℝ] ℝ :=
  let R : Axis → Vec →L[ℝ] ℝ := fun j => ContinuousLinearMap.proj j
  R i + R 0 + R 1 + R 2

theorem coupled_entry (i j : Axis) :
    coupledRow i (Pi.single j 1) = eye i j + 1 := by
  simp only [coupledRow,ContinuousLinearMap.add_apply,ContinuousLinearMap.proj_apply,
    Pi.single_apply,eye]
  fin_cases j <;> simp

def denseKernel : Kernel (Amplitudes n) :=
  patchKernel p (fun _ _ => 1) (fun _ => coupledRow)

theorem dense_anchored : Anchored (denseKernel p) b :=
  patch_anchored p _ _

theorem dense_visible : Visible (denseKernel p) b := by
  apply patch_visible
  intro k h
  exact one_ne_zero (congrFun h 0)

theorem dense_value (q : Amplitudes n) (k : Fin n) (i : Axis) :
    displ (denseKernel p) q (p.center k) i = q k := by
  rw [denseKernel,patch_value,one_mul]

theorem dense_matrix (q : Amplitudes n) (k : Fin n) (i j : Axis) :
    matrix (denseKernel p) q (p.center k) i j = eye i j + (eye i j + 1) * q k := by
  rw [matrix,Pi.add_apply,Pi.add_apply,denseKernel,patch_gradient,coupled_entry]

theorem dense_volume (q : Amplitudes n) (k : Fin n) :
    vol (denseKernel p) q (p.center k) = (1 + q k)^2 * (1 + 4 * q k) := by
  simp +decide only [vol,jac,Matrix.det_fin_three,Matrix.of_apply,dense_matrix,eye,
    if_true,if_false]
  ring

theorem dense_expands (q : Amplitudes n) (k : Fin n) (hk : 0 < q k) :
    place (denseKernel p) q (p.center k) ≠ p.center k ∧
    1 < vol (denseKernel p) q (p.center k) ∧
    ∀ i j, 0 < matrix (denseKernel p) q (p.center k) i j := by
  refine ⟨?_,?_,?_⟩
  · intro h
    have he := congrFun h 0
    rw [place,Pi.add_apply,dense_value] at he
    exact (lt_add_of_pos_right _ hk).ne' he
  · rw [dense_volume]
    have he : 1 < (1 + q k)^2 := one_lt_pow₀ (lt_add_of_pos_right _ hk) (by decide)
    exact one_lt_mul_of_lt_of_le he (by linarith only [hk])
  · intro i j
    rw [dense_matrix,eye]
    split <;> positivity

theorem dense_small {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ Good (denseKernel p) b.region, ‖q‖ < ε ∧ ∀ k, 0 < q k := by
  let u : Amplitudes n := (WithLp.equiv _ _).symm (fun _ => 1)
  have hu : Continuous (fun t : ℝ => t • u) := continuous_id.smul continuous_const
  have ht : Tendsto (fun t : ℝ => t • u) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hu.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hg := (open_good (denseKernel p) b.compact).mem_nhds (rest_good _ _)
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, t • u ∈ Good (denseKernel p) b.region := ht hg
  have hn : ∀ᶠ t : ℝ in 𝓝[>] 0, t • u ∈ Metric.ball (0 : Amplitudes n) ε :=
    ht (Metric.ball_mem_nhds _ hε)
  obtain ⟨t,ht',hg',hn'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from
    self_mem_nhdsWithin).and (hs.and hn)).exists
  rw [Metric.mem_ball,dist_zero_right] at hn'
  refine ⟨t • u,hg',hn',fun k => ?_⟩
  rw [PiLp.smul_apply]
  change 0 < t * 1
  simpa only [mul_one] using ht'

theorem dense_nontriangular (hn : 0 < n) : ¬ Triangular (denseKernel p) := by
  obtain ⟨q,_,_,hq⟩ := dense_small p zero_lt_one
  let k : Fin n := ⟨0,hn⟩
  intro h
  exact (dense_expands p q k (hq k)).2.1.ne' (triangular_volume _ h _ _)

theorem expanding_patches (b : Body) (hb : b.region.Nonempty) (n : ℕ) (hn : 0 < n) :
    ∃ L : Kernel (Amplitudes n), Anchored L b ∧ Visible L b ∧ ¬ Triangular L ∧
      ∀ ε : ℝ, 0 < ε → ∃ q ∈ Good L b.region, ‖q‖ < ε ∧
        ∃ x ∈ interior b.region, place L q x ≠ x ∧ 1 < vol L q x ∧
          ∀ i j, 0 < matrix L q x i j := by
  obtain ⟨p⟩ := patches_exist b hb n
  refine ⟨denseKernel p,dense_anchored p,dense_visible p,dense_nontriangular p hn,?_⟩
  intro ε hε
  obtain ⟨q,hg,hs,hq⟩ := dense_small p hε
  let k : Fin n := ⟨0,hn⟩
  exact ⟨q,hg,hs,p.center k,p.inside k,dense_expands p q k (hq k)⟩

end Kasumi.FreeBoundary.Medium.Global
end
#print axioms Kasumi.FreeBoundary.Medium.Global.coupled_entry
#print axioms Kasumi.FreeBoundary.Medium.Global.dense_anchored
#print axioms Kasumi.FreeBoundary.Medium.Global.dense_visible
#print axioms Kasumi.FreeBoundary.Medium.Global.dense_value
#print axioms Kasumi.FreeBoundary.Medium.Global.dense_matrix
#print axioms Kasumi.FreeBoundary.Medium.Global.dense_volume
#print axioms Kasumi.FreeBoundary.Medium.Global.dense_expands
#print axioms Kasumi.FreeBoundary.Medium.Global.dense_small
#print axioms Kasumi.FreeBoundary.Medium.Global.dense_nontriangular
#print axioms Kasumi.FreeBoundary.Medium.Global.expanding_patches
