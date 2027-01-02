import medium_acc_record

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

open Bar

structure MaterialError (b p t : ℝ) : Prop where
  shift : |q measuredB t - q b t| ≤ 81/10^11
  speed : |Bar.speed measuredB t - Bar.speed b t| ≤ 162/10^11
  water : ∀ y ∈ Icc (0:ℝ) (1/8),
    |Bar.water measuredB t y - Bar.water b t y| ≤ 81/10^11 ∧
    |pressure measuredB measuredP 1 t y - pressure b p 1 t y| ≤ 183/10^11
  solid : ∀ y ∈ Icc (0:ℝ) 1,
    |Bar.solid measuredB (1/8) t y - Bar.solid b (1/8) t y| ≤ 81/10^11 ∧
    |velocity measuredB t y - velocity b t y| ≤ 162/10^11 ∧
    |(preload measuredB (1/8) 1 3 y - measuredP*t^4) -
      Bar.stress b (1/8) 1 3 (modulus b p) (loss b p) t y| ≤ 426/10^11

theorem bar_identity {b p k t : ℝ} {d : Fin 4 → ℝ}
    (hr : Receiver b p (1/8) 1 3 k d t) (y : ℝ) :
    Bar.stress b (1/8) 1 3 k d t y = preload b (1/8) 1 3 y - p*t^4 := by
  have h := hr.contact.2.2
  unfold Bar.stress Bar.pressure preload at *
  linarith

theorem material_error {b p t : ℝ} (h : Reading b p) (ht : t ∈ Icc (1/2:ℝ) 1)
    (hr : Receiver b p (1/8) 1 3 (modulus b p) (loss b p) t) :
    MaterialError b p t := by
  have h0 : 0 ≤ t := by linarith [ht.1]
  have unit (j : ℕ) : |t^j| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ h0 ht.2
  have hq : |q measuredB t - q b t| ≤ 81/10^11 := by
    rw [q,q,← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (unit 2)).trans h.position
  have hv : |Bar.speed measuredB t - Bar.speed b t| ≤ 162/10^11 := by
    rw [Bar.speed,Bar.speed,← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h1 : |t| ≤ 1 := by simpa only [pow_one] using unit 1
    exact (mul_le_of_le_one_right (by positivity) h1).trans (by linarith [h.position])
  have hp : |(measuredP-p)*t^4| ≤ 162/10^11 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (unit 4)).trans h.pressure
  refine ⟨hq,hv,?_,?_⟩
  · intro y hy
    refine ⟨by rw [water,water,add_sub_add_right_eq_sub]; exact hq,?_⟩
    have e : |(measuredB-b)*y| ≤ (81/10^11)*(1/8) := by
      rw [abs_mul,abs_of_nonneg hy.1]
      exact mul_le_mul h.position hy.2 hy.1 (by norm_num)
    unfold pressure
    rw [abs_le]
    constructor <;> linarith [abs_le.mp e,abs_le.mp hp]
  · intro y hy
    have hs : |1-y| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hy.1,hy.2]
    rw [solid,solid,add_sub_add_left_eq_sub,← sub_mul,abs_mul,
      velocity,velocity,← sub_mul,abs_mul,bar_identity hr]
    refine ⟨(mul_le_of_le_one_right (abs_nonneg _) hs).trans hq,
      (mul_le_of_le_one_right (abs_nonneg _) hs).trans hv,?_⟩
    have hy' : |(1/8:ℝ)+3*(y-y^2/2)| ≤ 13/8 := by
      rw [abs_le]
      constructor <;> nlinarith [hy.1,hy.2,sq_nonneg (1-y)]
    have e : |(measuredB-b)*(1/8+3*(y-y^2/2))| ≤ (81/10^11)*(13/8) := by
      rw [abs_mul]
      exact mul_le_mul h.position hy' (abs_nonneg _) (by norm_num)
    unfold preload
    rw [abs_le]
    constructor <;> linarith [abs_le.mp e,abs_le.mp hp]

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.bar_identity
#print axioms Kasumi.FreeBoundary.Medium.Driven.material_error
