import material_repair

noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open Set Filter
open scoped Topology

variable {a b k p : ℝ}

def well (a b : ℝ) := Real.sqrt ((a^2-4*b^2)/2)
def matchPressure (a b k p : ℝ) := p/(a^2*b^4) + 2*k*b^2/a

theorem branch_iff (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (p : ℝ) :
    (∃ s : ℝ, 0 < s ∧ first k p (axial a b s) 1 2 = 0) ↔ 2*b < a := by
  have te (s : ℝ) : first k p (axial a b s) 1 2 =
      (2*k/3)*s*(4*b^2+2*s^2-a^2) := congrFun (axial_traction ha hb s k p) 1
  constructor
  · rintro ⟨s,hs,h⟩
    rw [te] at h
    have he := (mul_eq_zero.mp h).resolve_left (by positivity)
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 2*b+a by positivity)]
  · intro h
    have hq : 0 < (a^2-4*b^2)/2 := by
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < a+2*b by positivity)]
    refine ⟨well a b,Real.sqrt_pos.mpr hq,?_⟩
    rw [te,well,Real.sq_sqrt hq.le]
    ring

theorem matched_wells (hb : 0 < b) (ha : 2*b < a) (hk : 0 < k) (p : ℝ) :
    0 < well a b ∧ (well a b)^2 = (a^2-4*b^2)/2 ∧
    ∀ s : ℝ, s^2 = (well a b)^2 →
      (fun i => first k p (axial a b s) i 2) = ![0,0,-(a*b*matchPressure a b k p)] ∧
      old k p (axial a b s) = old k p (axial a b 0) - k/3*s^4 ∧
      ∀ r, old k p (axial a b r) - old k p (axial a b s) = k/3*(r^2-s^2)^2 ∧
        (old k p (axial a b r) = old k p (axial a b s) ↔ r = s ∨ r = -s) := by
  have h : 0 < a := by linarith
  have hq : 0 < (a^2-4*b^2)/2 := by
    nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < a+2*b by positivity)]
  have he := Real.sq_sqrt hq.le
  refine ⟨Real.sqrt_pos.mpr hq,he,?_⟩
  intro s hs
  have hs' := hs.trans he
  refine ⟨?_,?_,?_⟩
  · rw [axial_traction h hb,hs']
    funext i
    fin_cases i <;> simp [matchPressure] <;> field_simp
    ring
  · rw [axial_well,show s^4 = (s^2)^2 by ring,hs']
    ring
  · intro r
    have hdiff : old k p (axial a b r) - old k p (axial a b s) = k/3*(r^2-s^2)^2 := by
      rw [axial_well,axial_well a b s,hs']
      ring
    refine ⟨hdiff,?_⟩
    rw [← sub_eq_zero,hdiff,mul_eq_zero]
    simp [ne_of_gt hk,sub_eq_zero,sq_eq_sq_iff_eq_or_eq_neg]

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.branch_iff
#print axioms Kasumi.FreeBoundary.Material.matched_wells
