import ImpactCylinderRimAperture

/-! Explicit compact reconstruction. Componentwise amplification factors
collapse to the front factor as soon as p ≥ 8612/1007. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def compactWeights (p : ℝ) : Fin 5 → Channels :=
  ![![(p+1)/p,-1/p,0,0,0],
    ![-1058/(1007*p),0,-3659/(2014*p),5313/(1007*p),-4851/(2014*p)],
    ![621/(1007*p),0,-4899/(4028*p),-6237/(2014*p),14889/(4028*p)],
    ![-4725/(4028*p),0,37275/(16112*p),-16905/(8056*p),15435/(16112*p)],
    ![2445/(4028*p),1/p,11593/(16112*p),-651/(8056*p),-36183/(16112*p)]]

def closedDecode (p : ℝ) (s : Channels) : Channels := fun i => ∑ j, compactWeights p i j * s j

def compactCost (p : ℝ) : Channels :=
  ![1+2/p,10626/(1007*p),17373/(2014*p),26355/(4028*p),37485/(8056*p)]

variable {p : ℝ}

theorem compact_inverse (x : Channels) (h : p ≠ 0) : closedDecode p (compactMatrix p x) = x := by
  funext k
  fin_cases k <;>
    simp [closedDecode,compactWeights,compactMatrix,rawTotal,Fin.sum_univ_five] <;>
    field_simp <;> ring

theorem compact_norm (k : Fin 5) (h : 0 < p) :
    ∑ j, |compactWeights p k j| = compactCost p k := by
  fin_cases k <;> simp [compactWeights,compactCost,Fin.sum_univ_five,abs_div,abs_mul,abs_inv,
      abs_of_pos h,abs_of_pos (add_pos h one_pos)] <;>
    field_simp <;> ring

theorem joint_factor_iff (h : 0 < p) :
    (∀ i, compactCost p i ≤ 1 + 2/p) ↔ 8612/1007 ≤ p := by
  have he (x y : ℝ) (hy : 0 < y) :
      x/(y*p) ≤ 1+2/p ↔ x ≤ (p+2)*y := by
    rw [show 1+2/p = (p+2)/p by field_simp,
      div_le_div_iff₀ (mul_pos hy h) h,← mul_assoc, mul_le_mul_iff_of_pos_right h]
  constructor
  · intro hq
    have ht : 10626/(1007*p) ≤ 1 + 2/p := hq 1
    rw [he _ _ (by norm_num)] at ht
    linarith
  intro ht i
  fin_cases i <;> simp [compactCost] <;> rw [he _ _ (by norm_num)] <;> linarith

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.compact_inverse
#print axioms Kasumi.Impact.Atlas.Cylinder.compact_norm
#print axioms Kasumi.Impact.Atlas.Cylinder.joint_factor_iff
