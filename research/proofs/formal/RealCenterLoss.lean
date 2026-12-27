import RealCenterGap
import RealCenterWindow

/-! Prices on the right part of the cubic record dominate the cost of the left inner endpoint once the harmonic mean is excluded. -/
namespace Kasumi.Condition.RealCenter
open Cut Fiber Filter Topology

open Buried Buried.Hermite PressureScan BuriedFV
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {A : Train pairRange} {c x y z K : ℝ} {k v : ℚ}

noncomputable def loss (x : ℝ) :=
  price (plain tripleData) pairRange tripleData.t 486 490 x

theorem exact_loss (x : ℝ) : loss x=2/2205+|108/x-488/2205| := by
  unfold loss price risk best
  simp only [triple_value]
  norm_num

theorem loss_test (x K : ℝ) :
    loss x≤K ↔ 108/x-108/490≤K ∧ 108/486-108/x≤K := by
  rw [loss,price_window.1,triple_value,triple_value,triple_value]

theorem upper_symmetric {s : ℝ} (hs : s∈Set.Icc (0:ℝ) 2) :
    108/(488-s)+108/(488+s) ≤ 108/486+108/490 := by
  have h₁ : 0<488-s := by linarith only [hs.2]
  have h₂ : 0<488+s := by linarith only [hs.1]
  have h₃ : s^2≤4 := by nlinarith only [hs.1,hs.2]
  have hm : 108/(488-s)+108/(488+s)=105408/((488-s)*(488+s)) := by
    field_simp
    ring
  rw [hm,div_le_iff₀ (mul_pos h₁ h₂)]
  linarith only [h₃]

theorem loss_floor {s : ℝ} (hs : s∈Set.Icc (0:ℝ) 2)
    (hx : x∈Set.Icc (486:ℝ) 490) (hf : s≤|x-488|) (hk : loss x≤K) :
    108/(488-s)-108/490≤K := by
  have hh := (loss_test x K).mp hk
  have hp : 0<x := by linarith only [hx.1]
  rw [abs_eq_max_neg,le_max_iff] at hf
  rcases hf with hr|hl
  · have hv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤108)
      (show 0<488+s by linarith only [hs.1]) (show 488+s≤x by linarith only [hr])
    linarith only [upper_symmetric hs,hv,hh.2]
  have hv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤108)
    hp (show x≤488-s by linarith only [hl])
  linarith only [hv,hh.1]

end Kasumi.Condition.RealCenter
#print axioms Kasumi.Condition.RealCenter.exact_loss
#print axioms Kasumi.Condition.RealCenter.loss_test
#print axioms Kasumi.Condition.RealCenter.upper_symmetric
#print axioms Kasumi.Condition.RealCenter.loss_floor
