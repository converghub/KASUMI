import material_acoustic
import material_potential
import material_stress

noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open Set Filter
open scoped Topology

open Impact.Solid (cofactor cofactor_rate)

theorem det_line (F : Mat) (u n : Vec) (t : ℝ) :
    contract (cofactor (segment F (dyad u n) t)) (dyad u n) =
      jac (F + dyad u n) - jac F := by
  have hd := cofactor_rate _ t _ (segment_rate F (dyad u n) t)
  have he : (fun s => jac (segment F (dyad u n) s)) =
      fun s => jac F + s * (jac (F + dyad u n) - jac F) := by
    funext s
    rw [det_dyad]
    simp only [segment,one_smul]
  rw [he] at hd
  simpa using hd.unique (((hasDerivAt_id' t).mul_const (jac (F + dyad u n) - jac F)).const_add
    (jac F))

theorem rank_one_support {k p j r : ℝ} {F G : Mat} (hk : 0 ≤ k)
    (hj : 0 < j) (hr : 0 < r) (hJ : j^3 = jac F) (hR : r^3 = jac G)
    {u n : Vec} (he : G-F = dyad u n) :
    k*contract (G-F) (G-F) + p*(r^3-j^3)^2/(r^3*j^6) ≤
      lifted k p G r - lifted k p F j - contract (plusPiola k p F j) (G-F) := by
  have h := det_line F u n 0
  simp only [segment,zero_smul,add_zero,← he,add_sub_cancel] at h
  rw [plus_contract,h,← hJ,← hR]
  exact support hk hj hr hJ

theorem rank_one_monotone {k p j r : ℝ} {F G : Mat} (hk : 0 ≤ k) (hp : 0 ≤ p)
    (hj : 0 < j) (hr : 0 < r) (hJ : j^3 = jac F) (hR : r^3 = jac G)
    {u n : Vec} (he : G-F = dyad u n) :
    2*k*contract (G-F) (G-F) ≤
      contract (plusPiola k p G r) (G-F) - contract (plusPiola k p F j) (G-F) := by
  have h₀ := det_line F u n 0
  have h₁ := det_line F u n 1
  simp only [segment,zero_smul,add_zero,one_smul,← he,add_sub_cancel] at h₀ h₁
  rw [plus_contract,plus_contract,h₀,h₁,← hJ,← hR]
  exact strong_support hk hp hj hr hJ hR

theorem lifted_frame {Q : Mat} (hq : gram Q Q = eye) (k p j : ℝ) (F : Mat) :
    lifted k p (stretch Q F) j = lifted k p F j := by
  have he (A : Mat) : contract A A = trace (gram A A) := by
    simp only [contract,trace,gram]
    exact Finset.sum_comm
  simp only [lifted,excess,he,gram_frame Q F hq]

theorem same_dilation (a k p : ℝ) :
    old k p (axial a a 0) = lifted k p (axial a a 0) a := by
  have h : axial a a 0 = a • eye := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [axial,eye]
  rw [old,axial_jac,lifted,excess,axial_norm,h,elastic_scale,show a*a^2 = a^3 by ring]
  ring

/-- Equality of the scalar simple-shear experiment does not identify
the force on a plate normal to direction 3. -/
theorem pressure_test (k p s : ℝ) :
    let F := axial 1 1 s
    old k p F = lifted k p F 1 ∧
    first k p F 1 2 = plusPiola k p F 1 1 2 ∧
    first k p F 2 2 - plusPiola k p F 1 2 2 = 4*k*s^2/3 := by
  have h := axial_traction zero_lt_one zero_lt_one s k p
  have e := same_dilation 1 k p
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [axial_well,e,lifted,lifted,excess,excess,axial_norm,axial_norm]
    ring
  · rw [show first k p (axial 1 1 s) 1 2 = _ from congrFun h 1]
    simp [plusPiola,cofactor,Matrix.adjugate_fin_three,excess,axial,contract,Fin.sum_univ_three]
    ring
  · rw [show first k p (axial 1 1 s) 2 2 = _ from congrFun h 2]
    have h₂ (a b c : ℝ) : (![a,b,c] : Vec) 2 = c := rfl
    have hm (a b c : Vec) : (![a,b,c] : Mat) 2 = c := rfl
    simp [plusPiola,cofactor,Matrix.adjugate_fin_three,axial,h₂,hm]
    ring

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.det_line
#print axioms Kasumi.FreeBoundary.Material.rank_one_support
#print axioms Kasumi.FreeBoundary.Material.rank_one_monotone
#print axioms Kasumi.FreeBoundary.Material.lifted_frame
#print axioms Kasumi.FreeBoundary.Material.same_dilation
#print axioms Kasumi.FreeBoundary.Material.pressure_test
