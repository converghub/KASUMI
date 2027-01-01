import free_necessity
import material_repair
import material_quartic

/-! Work, plate measurements and rank-one traction for a quartic
shear potential in three dimensions. The fluid part remains p/J. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open Impact.Solid (cofactor cofactor_power cofactor_rate)

def quarticPiola (k p : ℝ) (F : Mat) (j : ℝ) : Mat :=
  fun i l => k*(2*(2*contract F F/3-j^2)*F i l - 2*contract F F/(3*j)*cofactor F i l) -
    p/j^6*cofactor F i l

theorem quartic_contract (k p : ℝ) (F : Mat) (j : ℝ) (H : Mat) :
    contract (quarticPiola k p F j) H =
      quarticLinear k p F j H (contract (cofactor F) H) := by
  simp only [contract,quarticPiola,quarticLinear,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

theorem quartic_rate {F : ℝ → Mat} {j : ℝ → ℝ} {t : ℝ} {B : Mat}
    (k p : ℝ) (hf : ∀ i l, HasDerivAt (fun s => F s i l) (B i l) t)
    (hj : 0 < j t) (he : ∀ s, (j s)^3 = jac (F s)) :
    HasDerivAt (fun s => quartic k p (F s) (j s)) (contract (quarticPiola k p (F t) (j t)) B) t := by
  let V := contract (cofactor (F t)) B
  have hd : HasDerivAt (fun s => (j s)^3) V t := by
    simp only [he]
    exact cofactor_rate F t B hf
  have hn : HasDerivAt (fun s => contract (F s) (F s)) (2*contract (F t) B) t := by
    refine (HasDerivAt.sum (u := Finset.univ) fun i _ => HasDerivAt.sum
      (u := Finset.univ) fun l _ => (hf i l).mul (hf i l)).congr_deriv ?_
    simp only [contract,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have hi : HasDerivAt (fun s => excess (F s) (j s)) (2*contract (F t) B - 2/(j t)*V) t := by
    refine (hn.sub (((cube_rate hj hd).pow 2).const_mul 3)).congr_deriv ?_
    field_simp
    ring
  rw [quartic_contract]
  refine ((((hn.mul hi).div_const 3).const_mul k).add
    ((hasDerivAt_const t p).div hd (pow_ne_zero 3 hj.ne'))).congr_deriv ?_
  unfold quarticLinear V excess
  field_simp
  ring

theorem quartic_virial (k p : ℝ) {F : Mat} {j : ℝ} (hj : 0 < j) (hJ : j^3 = jac F) :
    contract (quarticPiola k p F j) F = 4*(quartic k p F j - p/j^3) - 3*p/j^3 := by
  have hc : contract (cofactor F) F = 3*jac F := by
    change ∑ i, Coupled.elastic (cofactor F) F i i = _
    simp [cofactor_power,eye,Fin.sum_univ_three]
  rw [quartic_contract,hc,← hJ,quarticLinear,quartic,excess]
  field_simp
  ring

theorem quartic_frame {Q : Mat} (hq : gram Q Q = eye) (k p j : ℝ) (F : Mat) :
    quartic k p (stretch Q F) j = quartic k p F j := by
  have he (A : Mat) : contract A A = trace (gram A A) := by
    simp only [contract,trace,gram]
    exact Finset.sum_comm
  simp only [quartic,excess,he,gram_frame Q F hq]

theorem quartic_dilation (a k p : ℝ) :
    old k p (axial a a 0) = quartic k p (axial a a 0) a := by
  have h : axial a a 0 = a • eye := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [axial,eye]
  rw [old,axial_jac,quartic,excess,axial_norm,h,elastic_scale,show a*a^2 = a^3 by ring]
  ring

/-- Equality of the scalar simple-shear experiment does not identify
the force on a plate normal to direction 3. -/
theorem quartic_test (k p s : ℝ) :
    let F := axial 1 1 s
    old k p F = quartic k p F 1 ∧
    first k p F 1 2 = quarticPiola k p F 1 1 2 ∧
    first k p F 2 2 - quarticPiola k p F 1 2 2 = 2*k*s^2/3 := by
  have h := axial_traction zero_lt_one zero_lt_one s k p
  have e := quartic_dilation 1 k p
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [axial_well,e,quartic,quartic,excess,excess,axial_norm,axial_norm]
    ring
  · rw [show first k p (axial 1 1 s) 1 2 = _ from congrFun h 1]
    simp [quarticPiola,cofactor,Matrix.adjugate_fin_three,excess,axial,contract,Fin.sum_univ_three]
    ring
  · rw [show first k p (axial 1 1 s) 2 2 = _ from congrFun h 2]
    have h₂ (a b c : ℝ) : (![a,b,c] : Vec) 2 = c := rfl
    have hm (a b c : Vec) : (![a,b,c] : Mat) 2 = c := rfl
    simp [quarticPiola,cofactor,Matrix.adjugate_fin_three,axial,h₂,hm,contract,Fin.sum_univ_three]
    ring

theorem traction_work (P : Mat) (u n : Vec) :
    contract P (dyad u n) = ∑ i, u i * ∑ l, P i l * n l := by
  simp only [contract,dyad,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

/-- A residual certificate uses the traction on just the compatible
plane, with a unit normal and arbitrary spatial orientation. -/
theorem traction_error {F G P Q : Mat} {u n : Vec} {a : ℝ} (ha : 0 ≤ a)
    (he : G-F = dyad u n) (hn : rowPair n n = 1)
    (hm : a*contract (G-F) (G-F) ≤ contract Q (G-F) - contract P (G-F)) :
    a^2*contract (G-F) (G-F) ≤ ∑ i, ((∑ l, Q i l*n l) - ∑ l, P i l*n l)^2 := by
  have hu : contract (G-F) (G-F) = rowPair u u := by
    rw [he]
    calc
      _ = rowPair u u * rowPair n n := by
        simp [contract,dyad,rowPair,Fin.sum_univ_three]
        ring
      _ = _ := by rw [hn,mul_one]
  let v := fun i => (∑ l, Q i l*n l) - ∑ l, P i l*n l
  have hv : a*rowPair u u ≤ rowPair u v := by
    rw [hu,he,traction_work,traction_work,← Finset.sum_sub_distrib] at hm
    simpa only [rowPair,v,mul_sub] using hm
  have hs : 0 ≤ a^2*rowPair u u - 2*a*rowPair u v + ∑ i, (v i)^2 := by
    have hz : 0 ≤ ∑ i, (a*u i - v i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine hz.trans_eq ?_
    simp only [rowPair,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hu]
  change a^2*rowPair u u ≤ ∑ i, (v i)^2
  linarith only [hs,mul_le_mul_of_nonneg_left hv ha]

theorem traction_injective {F G P Q : Mat} {u n : Vec} {a : ℝ} (ha : 0 < a)
    (he : G-F = dyad u n)
    (hm : a*contract (G-F) (G-F) ≤ contract Q (G-F) - contract P (G-F))
    (ht : ∀ i, ∑ l, Q i l * n l = ∑ l, P i l * n l) : G = F := by
  have hw : contract Q (G-F) = contract P (G-F) := by
    rw [he,traction_work,traction_work]
    simp only [ht]
  rw [hw,sub_self] at hm
  exact sub_eq_zero.mp (Drift.contract_self_zero
    (le_antisymm (nonpos_of_mul_nonpos_right hm ha) (matrix_positive _)))

theorem quartic_monotone {k p j r : ℝ} {F G : Mat} (hk : 0 ≤ k) (hp : 0 ≤ p)
    (hj : 0 < j) (hr : 0 < r) (hJ : j^3 = jac F) (hR : r^3 = jac G)
    {u n : Vec} (he : G-F = dyad u n) :
    k*(r^2+j^2)*contract (G-F) (G-F) ≤
      contract (quarticPiola k p G r) (G-F) - contract (quarticPiola k p F j) (G-F) := by
  have h₀ := det_line F u n 0
  have h₁ := det_line F u n 1
  simp only [segment,zero_smul,add_zero,one_smul,← he,add_sub_cancel] at h₀ h₁
  rw [quartic_contract,quartic_contract,h₀,h₁,← hJ,← hR]
  exact quartic_strong hk hp hj hr hJ hR

theorem quartic_error {k p j r : ℝ} {F G : Mat} (hk : 0 < k) (hp : 0 ≤ p)
    (hj : 0 < j) (hr : 0 < r) (hJ : j^3 = jac F) (hR : r^3 = jac G)
    {u n : Vec} (he : G-F = dyad u n) (hn : rowPair n n = 1) :
    (k*(r^2+j^2))^2*contract (G-F) (G-F) ≤
      ∑ i, ((∑ l, quarticPiola k p G r i l*n l) - ∑ l, quarticPiola k p F j i l*n l)^2 :=
  traction_error (by positivity) he hn (quartic_monotone hk.le hp hj hr hJ hR he)

/-- At a coherent interface within the same solid, the quartic law
precludes a nontrivial rank-one jump carrying the same traction. -/
theorem quartic_unique {k p j r : ℝ} {F G : Mat} (hk : 0 < k) (hp : 0 ≤ p)
    (hj : 0 < j) (hr : 0 < r) (hJ : j^3 = jac F) (hR : r^3 = jac G)
    {u n : Vec} (he : G-F = dyad u n)
    (ht : ∀ i, ∑ l, quarticPiola k p G r i l * n l = ∑ l, quarticPiola k p F j i l * n l) :
    G = F :=
  traction_injective (by positivity : 0 < k*(r^2+j^2)) he
    (quartic_monotone hk.le hp hj hr hJ hR he) ht

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.quartic_contract
#print axioms Kasumi.FreeBoundary.Material.quartic_rate
#print axioms Kasumi.FreeBoundary.Material.quartic_virial
#print axioms Kasumi.FreeBoundary.Material.quartic_frame
#print axioms Kasumi.FreeBoundary.Material.quartic_dilation
#print axioms Kasumi.FreeBoundary.Material.quartic_test
#print axioms Kasumi.FreeBoundary.Material.traction_work
#print axioms Kasumi.FreeBoundary.Material.traction_error
#print axioms Kasumi.FreeBoundary.Material.traction_injective
#print axioms Kasumi.FreeBoundary.Material.quartic_monotone
#print axioms Kasumi.FreeBoundary.Material.quartic_error
#print axioms Kasumi.FreeBoundary.Material.quartic_unique
