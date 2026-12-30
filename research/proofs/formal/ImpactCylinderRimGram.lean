import ImpactCylinderRimRigidity

/-! Rigidity of the optimal shape. No regularity, symmetry or linearity
is required of the reconstruction algorithm. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

variable {U : Quad} {D : Four → Rows} {E P M a : ℝ}

/-- Gram matrix of a centered regular tetrahedron of circumradius √3 a. -/
def Simplex (U : Quad) (a : ℝ) :=
  ∀ i k, dot (U k) (U i) = if k = i then 3*a^2 else -a^2

def Tetrahedral (V : Fin 5 → Vec) (a : ℝ) :=
  ∃ j : Fin 5, V j = 0 ∧ Simplex (V ∘ j.succAbove) a

theorem sign_difference (i k : Four) (h : k ≠ i) :
    ∑ j, (hadamard j i - hadamard j k) * hadamard j i = 4 := by
  rw [Fin.sum_univ_four]
  fin_cases i <;> fin_cases k <;> simp [hadamard] at * <;> norm_num

theorem dot_transform (u : Vec) (U : Quad) (i : Four) :
    ∑ j, dot u (transform U j) * hadamard j i = 4 * dot u (U i) := by
  unfold dot
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,orthogonal_column,mul_left_comm (u _) 4]

theorem simplex_of_extremal (ha : 0 < a) (h : Width (centered U) E P M)
    (hc : Capped U a) (hP : P^2 ≤ (1/a)^2) : Simplex U a := by
  choose D hd using (fun j => measured_surjective h (signs j))
  obtain ⟨_,ht,hs⟩ := equality_case ha h hc (D:=D) hd hP
  have he (j i : Four) : (D j).1 + (3*a^2)/2*(D j).2.2 + dot (U i) (D j).2.1 =
      hadamard j i := by
    have hx : evaluate (D j) (U i) = hadamard j i := congrFun (hd j) i.succ
    unfold evaluate at hx
    rw [show dot (U i) (U i) = 3*a^2 from hs i] at hx
    exact hx
  intro i k
  split
  · rename_i heq
    rw [heq]
    exact hs i
  rename_i hki
  have hdif (j : Four) : dot (U i) (transform U j) - dot (U k) (transform U j) =
      4*a^2*(hadamard j i - hadamard j k) := by
    have hs' (u : Vec) : dot u (transform U j) = 4*a^2 * dot u (D j).2.1 := by
      simp only [ht,dot,Pi.smul_apply,smul_eq_mul,mul_left_comm (u _) (4*a^2),← Finset.mul_sum]
    rw [hs',hs',← mul_sub]
    exact congrArg (4*a^2 * ·) (by linarith [he j i,he j k])
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ =>
    congrArg (· * hadamard j i) (hdif j)
  simp only [sub_mul (dot _ _),Finset.sum_sub_distrib,dot_transform,
    mul_assoc (4*a^2),← Finset.mul_sum,sign_difference i k hki] at hsum
  linarith [show dot (U i) (U i) = 3*a^2 from hs i]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.sign_difference
#print axioms Kasumi.Impact.Atlas.Cylinder.dot_transform
#print axioms Kasumi.Impact.Atlas.Cylinder.simplex_of_extremal
