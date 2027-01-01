import material_common
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Second directional derivative of the stored energy at finite strain.
The volume term is differentiated on a neighbourhood where J stays positive. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open Finset Filter
open scoped Topology

def segment (F H : Mat) (t : ℝ) : Mat := F + t • H

def strainSlope (F H : Mat) : Mat :=
  deviator (fun i j => gram H F i j + gram F H i j)

theorem segment_rate (F H : Mat) (t : ℝ) (i j : Axis) :
    HasDerivAt (fun s => segment F H s i j) (H i j) t := by
  simpa [segment] using (((hasDerivAt_id' t).mul_const (H i j)).const_add (F i j))

theorem strain_rate_at_origin (F H : Mat) (i j : Axis) :
    HasDerivAt (fun s => shearStrain (segment F H s) i j) (strainSlope F H i j) 0 := by
  let D := fun i j => gram H F i j + gram F H i j
  have h (i j : Axis) : HasDerivAt (fun s => gram (segment F H s) (segment F H s) i j)
      (D i j) 0 := by
    simpa only [gram,D,segment,zero_smul,add_zero,sum_add_distrib] using
      HasDerivAt.sum (u := univ) fun k _ => (segment_rate F H 0 k i).mul (segment_rate F H 0 k j)
  have ht : HasDerivAt (fun s => trace (gram (segment F H s) (segment F H s))) (trace D) 0 :=
    HasDerivAt.sum (u := univ) fun k _ => h k k
  exact (h i j).sub ((ht.div_const 3).mul_const (eye i j))

theorem slope_rate_at_origin (F H : Mat) (i j : Axis) :
    HasDerivAt (fun s => strainSlope (segment F H s) H i j) (2*shearStrain H i j) 0 := by
  let D := fun s i j => gram H (segment F H s) i j + gram (segment F H s) H i j
  have h (i j : Axis) : HasDerivAt (fun s => D s i j) (2*gram H H i j) 0 := by
    have hl : HasDerivAt (fun s => gram H (segment F H s) i j) (gram H H i j) 0 :=
      HasDerivAt.sum (u := univ) fun k _ => (segment_rate F H 0 k j).const_mul (H k i)
    have hr : HasDerivAt (fun s => gram (segment F H s) H i j) (gram H H i j) 0 :=
      HasDerivAt.sum (u := univ) fun k _ => (segment_rate F H 0 k i).mul_const (H k j)
    rw [two_mul]
    exact hl.add hr
  have ht : HasDerivAt (fun s => trace (D s)) (2*trace (gram H H)) 0 := by
    rw [trace,mul_sum]
    exact HasDerivAt.sum (u := univ) fun k _ => h k k
  refine ((h i j).sub ((ht.div_const 3).mul_const (eye i j))).congr_deriv ?_
  unfold shearStrain deviator
  ring

theorem elastic_second (F H : Mat) :
    HasDerivAt (deriv (fun s => elastic (segment F H s)))
      (contract (strainSlope F H) (strainSlope F H) +
        2 * contract (shearStrain F) (gram H H)) 0 := by
  have hd : deriv (fun s => elastic (segment F H s)) =
      fun s => contract (shearStrain (segment F H s)) (strainSlope (segment F H s) H) := by
    funext s
    rw [(elastic_potential (segment F H) s H (segment_rate F H s)).deriv,
      strainSlope,shear_rate]
  rw [hd,← shear_deviator F (gram H H)]
  have h := HasDerivAt.sum (u := univ) fun i _ =>
    HasDerivAt.sum (u := univ) fun j _ =>
      (strain_rate_at_origin F H i j).mul (slope_rate_at_origin F H i j)
  simpa only [contract,shearStrain,segment,zero_smul,add_zero,sum_add_distrib,
    mul_sum,show ∀ a b : ℝ, a * (2*b) = 2*(a*b) from fun _ _ => by ring] using h

/-- The full stored energy includes compression. The determinant is affine
on rank-one lines. Its slope enters the acoustic form only through a square. -/
theorem full_second {F H : Mat} {d : ℝ} (k p : ℝ) (hj : 0 < jac F)
    (ha : ∀ t : ℝ, jac (segment F H t) = jac F + t*d) :
    HasDerivAt (deriv (fun s => old k p (segment F H s)))
      (k * (contract (strainSlope F H) (strainSlope F H) +
        2 * contract (shearStrain F) (gram H H)) + 2*p*d^2/(jac F)^3) 0 := by
  let J := fun s => jac F + s*d
  have he : J 0 = jac F := by simp [J]
  have hJ (s) : HasDerivAt J d s := by
    simpa [J] using (((hasDerivAt_id' s).mul_const d).const_add (jac F))
  have h0 : J 0 ≠ 0 := he.symm ▸ hj.ne'
  have hq : HasDerivAt (fun s => -(p*d) / (J s)^2) (2*p*d^2/(jac F)^3) 0 := by
    refine ((hasDerivAt_const 0 (-(p*d))).div ((hJ 0).pow 2) (pow_ne_zero 2 h0)).congr_deriv ?_
    rw [he]
    field_simp
    ring
  apply (((elastic_second F H).const_mul k).add hq).congr_of_eventuallyEq
  filter_upwards [(hJ 0).continuousAt.eventually_ne h0] with s hs
  simp only [old,ha]
  have hd := elastic_potential (segment F H) s H (segment_rate F H s)
  have hp := (hasDerivAt_const s p).div (hJ s) hs
  change deriv (fun t => k * elastic (segment F H t) + p / J t) s =
    k * deriv (fun t => elastic (segment F H t)) s + -(p*d)/(J s)^2
  rw [((hd.const_mul k).add hp).deriv,hd.deriv,zero_mul,zero_sub]

set_option maxHeartbeats 800000 in
theorem det_dyad (F : Mat) (u n : Vec) (t : ℝ) :
    jac (segment F (dyad u n) t) = jac F + t * (jac (segment F (dyad u n) 1) - jac F) := by
  simp [jac,Matrix.det_fin_three,segment,dyad]
  ring

def acoustic (k p : ℝ) (F : Mat) (u n : Vec) : ℝ :=
  deriv (deriv (fun s => old k p (segment F (dyad u n) s))) 0

theorem acoustic_formula {F : Mat} (k p : ℝ) (hj : 0 < jac F) (u n : Vec) :
    acoustic k p F u n =
    k * (contract (strainSlope F (dyad u n)) (strainSlope F (dyad u n)) +
      2 * contract (shearStrain F) (gram (dyad u n) (dyad u n))) +
    2*p*(jac (segment F (dyad u n) 1) - jac F)^2/(jac F)^3 :=
  (full_second k p hj (det_dyad F u n)).deriv

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.segment_rate
#print axioms Kasumi.FreeBoundary.Material.strain_rate_at_origin
#print axioms Kasumi.FreeBoundary.Material.slope_rate_at_origin
#print axioms Kasumi.FreeBoundary.Material.elastic_second
#print axioms Kasumi.FreeBoundary.Material.full_second
#print axioms Kasumi.FreeBoundary.Material.det_dyad
#print axioms Kasumi.FreeBoundary.Material.acoustic_formula
