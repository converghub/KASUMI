import ImpactFiberStability
import ImpactFiberReinforced

/-! Second variations along arbitrary three-dimensional rank-one lines.
The correction is a sum of squares with zero residual on every tilt, so
its curvature there is exactly the norm of the linearised mismatch. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled Finset PhaseAffine CrystalStability Filter Topology

def tangent (J G : ℝ) (a b : Vec) : Mat :=
  let F := tilt J G
  crossRate F a b - targetRate J G (jacRate F a b) (crossRate F a b 1 2)

def mismatchLine (F : Mat) (a b : Vec) (i j : Axis) (t : ℝ) :=
  mismatch (variation F a b t) i j

theorem mismatch_smooth (F : Mat) (a b : Vec) (i j : Axis) :
    ContDiff ℝ 2 (mismatchLine F a b i j) := by
  have hg (m n : Axis) : ContDiff ℝ 2
      (fun t => gram (variation F a b t) (variation F a b t) m n) := by
    simp only [expanded_gram]
    exact (contDiff_const.add (contDiff_id.mul contDiff_const)).add
      ((contDiff_id.pow 2).mul contDiff_const)
  have hj : ContDiff ℝ 2 (fun t => jac (variation F a b t)) := by
    simp only [affine_jacobian]
    exact contDiff_const.add (contDiff_id.mul contDiff_const)
  apply (hg i j).sub (g:=fun t =>
    target (jac (variation F a b t)) (gram (variation F a b t) (variation F a b t) 1 2) i j)
  fin_cases i <;> fin_cases j
  · exact hj.pow 2
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const.add ((hg 1 2).pow 2)
  · exact hg 1 2
  · exact contDiff_const
  · exact hg 1 2
  · exact contDiff_const

theorem mismatch_deriv (J G : ℝ) (a b : Vec) (i j : Axis) :
    HasDerivAt (mismatchLine (tilt J G) a b i j) (tangent J G a b i j) 0 := by
  let F := tilt J G
  have hg (m n : Axis) :
      HasDerivAt (fun t => gram (variation F a b t) (variation F a b t) m n)
        (crossRate F a b m n) 0 := by
    simp only [expanded_gram]
    have h := hasDerivAt_id' (0:ℝ)
    apply (((h.mul_const (crossRate F a b m n)).const_add (gram F F m n)).add
      ((h.pow 2).mul_const (dot a a * b m * b n))).congr_deriv
    ring
  have hj : HasDerivAt (fun t => jac (variation F a b t)) (jacRate F a b) 0 := by
    simp only [affine_jacobian]
    exact affine_rate _ _ _
  have h := target_derivative hj (hg 1 2) i j
  have h0 : variation F a b 0 = F := by funext x y; simp [variation]
  rw [h0,show jac F = J from tilt_jac _ _,show gram F F 1 2 = G from tilt_gram _ _] at h
  exact (hg i j).sub h

theorem correction_second (J G : ℝ) (a b : Vec) :
    HasDerivAt (deriv (fun t =>
      let R := mismatch (variation (tilt J G) a b t)
      contract R R)) (2 * contract (tangent J G a b) (tangent J G a b)) 0 := by
  let f := mismatchLine (tilt J G) a b
  have hs (i j) : ContDiff ℝ 2 (f i j) := mismatch_smooth _ _ _ _ _
  have hd (i j) (t : ℝ) : HasDerivAt (fun s => f i j s * f i j s)
      (2 * (f i j t * deriv (f i j) t)) t := by
    have h := ((hs i j).differentiable (by norm_num) t).hasDerivAt
    apply (h.mul h).congr_deriv
    ring
  have hz (i j) : f i j 0 = 0 := by
    have h0 : variation (tilt J G) a b 0 = tilt J G := by funext x y; simp [variation]
    simp [f,mismatchLine,h0,tilt_mismatch]
  have hdd (i j) : HasDerivAt (fun t => 2 * (f i j t * deriv (f i j) t))
      (2 * (tangent J G a b i j * tangent J G a b i j)) 0 := by
    have h : HasDerivAt (f i j) (tangent J G a b i j) 0 := mismatch_deriv _ _ _ _ _ _
    have h' : ContDiff ℝ 1 (deriv (f i j)) := ((contDiff_succ_iff_deriv (n:=1)).mp (hs i j)).2.2
    apply ((h.mul ((h'.differentiable le_rfl 0).hasDerivAt)).const_mul 2).congr_deriv
    rw [hz,h.deriv,zero_mul,add_zero]
  have he : deriv (fun t =>
      let R := mismatch (variation (tilt J G) a b t)
      contract R R) = fun t => ∑ i, ∑ j, 2 * (f i j t * deriv (f i j) t) := by
    funext t
    exact (HasDerivAt.sum (u:=univ) fun i _ =>
      HasDerivAt.sum (u:=univ) fun j _ => hd i j t).deriv
  rw [he]
  simp only [contract,mul_sum]
  exact HasDerivAt.sum (u:=univ) fun i _ =>
    HasDerivAt.sum (u:=univ) fun j _ => hdd i j

theorem line_deriv {W : Mat → ℝ} {P : Mat → Mat} (h : Potential W P)
    (F : Mat) (a b : Vec) (t : ℝ) :
    HasDerivAt (fun s => W (variation F a b s))
      (contract (P (variation F a b t)) (outer a b)) t :=
  h _ _ _ (fun _ _ => affine_rate _ _ _)

def fiberForm (k J G : ℝ) (a b : Vec) :=
  k * ((crossRate (tilt J G) a b 1 2)^2 +
    contract (tangent J G a b) (tangent J G a b) + 2*G*(dot a a * b 1 * b 2))

theorem reinforced_second (k J G : ℝ) (a b : Vec) :
    HasDerivAt (deriv (fun t => reinforced k (variation (tilt J G) a b t)))
      (fiberForm k J G a b) 0 := by
  let F := tilt J G
  let C := fun t =>
    let R := mismatch (variation F a b t)
    contract R R
  have hc (t : ℝ) : DifferentiableAt ℝ C t := by
    refine DifferentiableAt.sum fun i _ => DifferentiableAt.sum fun j _ => ?_
    have h := (mismatch_smooth F a b i j).differentiable (by norm_num) t
    exact h.mul h
  have he : deriv (fun t => reinforced k (variation F a b t)) =
      fun t => deriv (fun s => store k (variation F a b s)) t + k/2 * deriv C t := by
    funext t
    exact (((line_deriv (potential k) F a b t).differentiableAt.hasDerivAt).add
      ((hc t).hasDerivAt.const_mul (k/2))).deriv
  rw [he]
  apply ((fiber_second k F a b).add ((correction_second J G a b).const_mul (k/2))).congr_deriv
  unfold F fiberForm
  rw [tilt_gram]
  ring

def totalLine (U : ℝ → ℝ) (k J G : ℝ) (a b : Vec) (t : ℝ) :=
  let F := variation (tilt J G) a b t
  reinforced k F + U (jac F)

theorem total_second {U : ℝ → ℝ} {J K : ℝ} (hU : ∀ᶠ x in 𝓝 J, DifferentiableAt ℝ U x)
    (hK : HasDerivAt (deriv U) K J) (k G : ℝ) (a b : Vec) :
    HasDerivAt (deriv (totalLine U k J G a b))
      (fiberForm k J G a b + K * (jacRate (tilt J G) a b)^2) 0 := by
  let L := jacRate (tilt J G) a b
  have hj (t : ℝ) : HasDerivAt (fun s => J + s*L) L t := affine_rate _ _ _
  have h0 : J + 0*L = J := by ring
  have hu : HasDerivAt (fun t => deriv U (J + t*L) * L) (K * L^2) 0 := by
    have hd : HasDerivAt (deriv U) K (J + 0*L) := h0.symm ▸ hK
    apply ((hd.comp 0 (hj 0)).mul_const L).congr_deriv
    ring
  apply ((reinforced_second k J G a b).add hu).congr_of_eventuallyEq
  have ht : Tendsto (fun t => J + t*L) (𝓝 0) (𝓝 J) := by
    simpa only [ContinuousAt,h0] using (hj 0).continuousAt
  filter_upwards [ht.eventually hU] with t ht'
  unfold totalLine
  simp only [affine_jacobian,tilt_jac]
  exact (((line_deriv (reinforced_potential k) (tilt J G) a b t).differentiableAt.hasDerivAt).add
    (ht'.hasDerivAt.comp t (hj t))).deriv

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.mismatch_smooth
#print axioms Kasumi.Impact.Atlas.Rail.mismatch_deriv
#print axioms Kasumi.Impact.Atlas.Rail.correction_second
#print axioms Kasumi.Impact.Atlas.Rail.line_deriv
#print axioms Kasumi.Impact.Atlas.Rail.reinforced_second
#print axioms Kasumi.Impact.Atlas.Rail.total_second
