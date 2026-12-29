import ImpactCylinderRimBounds

/-! The centered tetrahedron attains the simultaneous energy, momentum
and mass error factors 1, 1/a and 4/(3a²). -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

variable {a ε : ℝ}

theorem decode_sub (a : ℝ) (s t : Samples) : decode a (s-t) = decode a s - decode a t := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    fin_cases i <;> simp [decode] <;> ring
  simp [decode]
  ring

theorem decode_orthogonal (ha : 0 < a) (s : Samples) :
    16*a^2 * sqv (decode a s).2.1 + (s 1+s 2+s 3+s 4)^2 =
      4*((s 1)^2+(s 2)^2+(s 3)^2+(s 4)^2) := by
  simp [sqv,dot,decode,Fin.sum_univ_three]
  field_simp
  ring

theorem decode_limits (ha : 0 < a) (s : Samples) (hs : ∀ i, |s i| ≤ ε) :
    Limits (decode a s) (ε*1) (ε*(1/a)) (ε*(4/(3*a^2))) := by
  refine ⟨(hs 0).trans (mul_one _).symm.le,?_,?_⟩
  · have he (i : Fin 5) : (s i)^2 ≤ ε^2 := sq_le_sq.mpr ((hs i).trans (le_abs_self _))
    have hk := decode_orthogonal ha s
    apply le_of_mul_le_mul_left _ (show 0 < 16*a^2 by positivity)
    rw [show 16*a^2 * (ε*(1/a))^2 = 16*ε^2 by field_simp; ring]
    linarith [he 1,he 2,he 3,he 4,sq_nonneg (s 1+s 2+s 3+s 4)]
  have hb (i : Fin 5) := abs_le.mp (hs i)
  have hu : |s 1+s 2+s 3+s 4-4*s 0| ≤ 8*ε := by
    rw [abs_le]
    constructor <;> linarith [hb 0,hb 1,hb 2,hb 3,hb 4]
  change |(s 1+s 2+s 3+s 4-4*s 0)/(6*a^2)| ≤ _
  rw [abs_div,abs_of_pos (show 0 < 6*a^2 by positivity)]
  exact (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ 6*a^2)).trans
    (le_of_eq (by field_simp; ring))

theorem robust_tetra (ha : 0 < a) (ε : ℝ) :
    Robust (tetra a) (decode a) ε 1 (1/a) (4/(3*a^2)) := by
  intro I β _ _ p W hp hc φ ht s hs
  have h := decode_limits ha (s - energyOnly p W φ ∘ tetra a) hs
  rwa [decode_sub,mechanical_decode ha.ne' hp hc ht] at h

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.decode_sub
#print axioms Kasumi.Impact.Atlas.Cylinder.decode_orthogonal
#print axioms Kasumi.Impact.Atlas.Cylinder.decode_limits
#print axioms Kasumi.Impact.Atlas.Cylinder.robust_tetra
