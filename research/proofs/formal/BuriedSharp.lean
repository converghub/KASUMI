import BuriedSensitivity

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

open Filter Topology

def Qualified (z w K : ℝ) :=
  ∀ p q : ℝ, 1 ≤ p → p ≤ q → q ≤ z → |offset q w-offset p w| ≤ K*|q-p|

theorem sharp_probe {z w K : ℝ} (hz : 1 < z) : Qualified z w K ↔ penalty z w ≤ K := by
  refine ⟨fun hk => ?_,fun hk p q hp hq hl =>
    (lipschitz hp hq hl w).trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _))⟩
  have hb (p q : ℝ) (hp : 1 ≤ p) (hq : p < q) (hl : q ≤ z) :
      |secant (shape p) (shape q)-w| ≤ K := by
    have hh := hk p q hp hq.le hl
    have he : offset q w-offset p w = (secant (shape p) (shape q)-w)*(q-p) := by
      unfold offset
      linear_combination probe_difference hp hq.le
    rw [he,abs_mul] at hh
    exact le_of_mul_le_mul_right hh (abs_pos.mpr (sub_pos.mpr hq).ne')
  apply max_le
  · have hc : ContinuousAt (fun q => |secant (shape 1) (shape q)-w|) 1 := by
      unfold secant shape
      fun_prop (disch := norm_num)
    have hh : |secant (shape 1) (shape 1)-w| ≤ K := by
      apply le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (1:ℝ)) hc.tendsto)
      filter_upwards [Ioo_mem_nhdsGT hz] with q hq
      exact hb 1 q le_rfl hq.1 hq.2.le
    simpa [secant,shape] using hh
  have hc : ContinuousAt (fun p => |secant (shape p) (shape z)-w|) z := by
    unfold secant shape
    fun_prop (disch := linarith)
  rw [show sensitivity z = secant (shape z) (shape z) by unfold sensitivity slope secant; ring]
  apply le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s:=Iio z) hc.tendsto)
  filter_upwards [Ioo_mem_nhdsLT hz] with p hp
  exact hb p z hp.1.le hp.2 le_rfl

theorem optimal_offset {z w K : ℝ} (hz : 1 < z) :
    Qualified z w K ↔ sensitivity z/2 + |w-sensitivity z/2| ≤ K := by
  rw [sharp_probe hz,penalty_eq hz.le]

end Kasumi.Buried
#print axioms Kasumi.Buried.sharp_probe
#print axioms Kasumi.Buried.optimal_offset
