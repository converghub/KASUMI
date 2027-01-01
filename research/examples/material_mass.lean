import material_estimate
import material_faces

noncomputable section
namespace Kasumi.FreeBoundary.Material.Pulse
open Coupled hiding elastic
open Set Filter
open scoped Topology

open Real
variable {n t z : ℝ}

/-- A time-dependent continuous spatial force, with the pointwise
one-norm on the two nonzero components. -/
def loadMap (n : ℝ) : C(ℝ × Icc (-2:ℝ) 0, ℝ) :=
  ⟨fun x => |forceY n x.1 x.2| + |forceZ n x.1 x.2|, by
    unfold forceY forceZ accel curve slope gainDD gain modeDD modeD mode remD cut cutD cutDD env
    fun_prop⟩

def forceSize (n t : ℝ) := ‖(loadMap n).curry t‖
def mass (n : ℝ) := ∫ t in (0:ℝ)..1, forceSize n t

theorem spatial_upper (hn : 1 ≤ n) (ht : t ∈ Icc 0 1) :
    forceSize n t ≤ 2048 * env n t / n := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have ht' := (envelope_bounds hn ht).1
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ 2048 * env n t / n)).mpr
  intro x
  change ‖|forceY n t x| + |forceZ n t x|‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact force_bound hn ht x.property

theorem integrated (hn : 1 ≤ n) : 0 ≤ mass n ∧ mass n ≤ 2048/n^2 := by
  have h : 0 < n := zero_lt_one.trans_le hn
  let F := fun u => 2048 * env n u / n^2
  let g := fun u => 2048 * env n u / n
  have hd (u : ℝ) : HasDerivAt F (g u) u := by
    have he := (((hasDerivAt_id' u).sub_const 1).const_mul n).exp
    refine ((he.const_mul 2048).div_const (n^2)).congr_deriv ?_
    unfold g env
    field_simp
    ring
  have hi : Continuous (forceSize n) := (loadMap n).curry.continuous.norm
  have hg : Continuous g := by unfold g env; fun_prop
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  · refine (intervalIntegral.integral_mono_on zero_le_one (hi.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _) (fun _ => spatial_upper hn)).trans ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      (hg.intervalIntegrable _ _)]
    exact (sub_le_self _ (by unfold F env; positivity)).trans_eq (by simp [F,env])

end Kasumi.FreeBoundary.Material.Pulse
end
#print axioms Kasumi.FreeBoundary.Material.Pulse.spatial_upper
#print axioms Kasumi.FreeBoundary.Material.Pulse.integrated
