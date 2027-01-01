import material_hessian
import material_volume

/-! The Legendre-Hadamard minimum at axisymmetric extension, measured
with Euclidean unit vectors. The pressure and the axial component of
both vectors only increase the minimum. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic

def axialMinimum (k a b : ℝ) := k * (2/3) * (4*b^2 - a^2)

def axialVector (a b : ℝ) (u : Vec) : Vec := ![a*u 0,b*u 1,b*u 2]

theorem slope_square (z n : Vec) :
    let A := deviator (dyad z n + dyad n z)
    contract A A = 2 * rowPair z z * rowPair n n + (2/3) * (rowPair z n)^2 := by
  simp [contract,deviator,dyad,trace,eye,rowPair,Fin.sum_univ_three]
  ring

theorem axial_slope (a b : ℝ) (u n : Vec) :
    strainSlope (axial a b 0) (dyad u n) =
      deviator (dyad (axialVector a b u) n + dyad n (axialVector a b u)) := by
  apply congrArg deviator
  funext i j
  fin_cases i <;> fin_cases j <;> simp [gram,dyad,axial,axialVector,Fin.sum_univ_three] <;> ring

theorem axial_extension (a b : ℝ) (u : Vec) :
    rowPair (axialVector a b u) (axialVector a b u) =
    b^2*rowPair u u + (a^2-b^2)*(u 0)^2 := by
  simp [rowPair,axialVector,Fin.sum_univ_three]
  ring

theorem axial_contraction (a b : ℝ) (u n : Vec) :
    contract (shearStrain (axial a b 0)) (gram (dyad u n) (dyad u n)) =
    rowPair u u * ((a^2-b^2)*(n 0)^2 - (a^2-b^2)/3 * rowPair n n) := by
  simp [contract,shearStrain,deviator,trace,gram,axial,dyad,eye,rowPair,Fin.sum_univ_three]
  ring

theorem axial_determinant_slope (a b : ℝ) (u n : Vec) :
    jac (segment (axial a b 0) (dyad u n) 1) - jac (axial a b 0) =
    b^2 * u 0 * n 0 + a*b*(u 1*n 1 + u 2*n 2) := by
  have h (i j : Axis) : segment (axial a b 0) (dyad u n) 1 i j =
      axial a b 0 i j + u i * n j := by rw [segment,one_smul]; rfl
  simp only [jac,Matrix.det_fin_three,Matrix.of_apply,h]
  simp [axial]
  ring

variable {k p a b : ℝ}

theorem axial_acoustic (ha : 0 < a) (hb : 0 < b) (k p : ℝ) (u n : Vec) :
    acoustic k p (axial a b 0) u n =
    axialMinimum k a b * rowPair u u * rowPair n n +
      k * (2*(a^2-b^2)*((u 0)^2*rowPair n n + (n 0)^2*rowPair u u) +
        (2/3)*(rowPair (axialVector a b u) n)^2) +
      2*p*(b^2 * u 0 * n 0 + a*b*(u 1*n 1 + u 2*n 2))^2/(a*b^2)^3 := by
  have hj : 0 < jac (axial a b 0) := by rw [axial_jac]; positivity
  rw [acoustic_formula k p hj,axial_determinant_slope,axial_jac,
    axial_slope,slope_square,axial_extension,axial_contraction,axialMinimum]
  ring

theorem acoustic_lower (hk : 0 < k) (hp : 0 < p) (hb : 0 < b) (hab : b ≤ a)
    (u n : Vec) :
    axialMinimum k a b * rowPair u u * rowPair n n ≤ acoustic k p (axial a b 0) u n := by
  have ha := hb.trans_le hab
  have h : 0 ≤ a^2 - b^2 := sub_nonneg.mpr (pow_le_pow_left₀ hb.le hab _)
  have hu := row_positive u
  have hn := row_positive n
  rw [axial_acoustic ha hb]
  exact le_trans (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))

theorem acoustic_attainment (ha : 0 < a) (hb : 0 < b) (k p : ℝ) :
    acoustic k p (axial a b 0) ![0,1,0] ![0,0,1] = axialMinimum k a b := by
  rw [axial_acoustic ha hb]
  have hz (x y z : ℝ) : (![x,y,z] : Vec) 2 = z := rfl
  norm_num [rowPair,axialVector,Fin.sum_univ_three,hz]

theorem sharp_coefficient (hk : 0 < k) (hp : 0 < p) (hb : 0 < b) (hab : b ≤ a) (r : ℝ) :
    (∀ u n : Vec, r * rowPair u u * rowPair n n ≤ acoustic k p (axial a b 0) u n) ↔
      r ≤ axialMinimum k a b := by
  constructor
  · intro h
    have hh := h ![0,1,0] ![0,0,1]
    rw [acoustic_attainment (hb.trans_le hab) hb] at hh
    simpa [rowPair,Fin.sum_univ_three] using hh
  · intro h u n
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (row_positive u))
      (row_positive n)).trans (acoustic_lower hk hp hb hab u n)

def StronglyElliptic (k p : ℝ) (F : Mat) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ u n : Vec, r * rowPair u u * rowPair n n ≤ acoustic k p F u n

theorem elliptic_iff (hk : 0 < k) (hp : 0 < p) (hb : 0 < b) (hab : b ≤ a) :
    StronglyElliptic k p (axial a b 0) ↔ a < 2*b := by
  have hm : 0 < axialMinimum k a b ↔ a < 2*b := by
    rw [axialMinimum,mul_pos_iff_of_pos_left (show 0 < k*(2/3) by positivity)]
    have h0 : 0 < 2*b+a := by linarith
    rw [show 4*b^2 - a^2 = (2*b+a)*(2*b-a) by ring,mul_pos_iff_of_pos_left h0,sub_pos]
  constructor
  · rintro ⟨r,hr,he⟩
    exact hm.mp (hr.trans_le ((sharp_coefficient hk hp hb hab r).mp he))
  · exact fun h => ⟨_,hm.mpr h,acoustic_lower hk hp hb hab⟩

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.slope_square
#print axioms Kasumi.FreeBoundary.Material.axial_slope
#print axioms Kasumi.FreeBoundary.Material.axial_extension
#print axioms Kasumi.FreeBoundary.Material.axial_contraction
#print axioms Kasumi.FreeBoundary.Material.axial_determinant_slope
#print axioms Kasumi.FreeBoundary.Material.axial_acoustic
#print axioms Kasumi.FreeBoundary.Material.acoustic_lower
#print axioms Kasumi.FreeBoundary.Material.acoustic_attainment
#print axioms Kasumi.FreeBoundary.Material.sharp_coefficient
#print axioms Kasumi.FreeBoundary.Material.elliptic_iff
