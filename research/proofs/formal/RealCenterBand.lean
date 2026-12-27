import RealCenterPrice
import ConditionCubicMoment

/-! A single sixth-order channel, with fixed positive error six, cuts a symmetric gap out of a fixed cubic history. -/
namespace Kasumi.Condition.RealCenter
open Cut Fiber Filter Topology

open Buried Buried.Hermite PressureScan BuriedFV
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {A : Train pairRange} {c x y z K : ℝ} {k v : ℚ}

theorem bounded_product (h₀ : x+y+z=0) (h₂ : x^2+y^2+z^2=6) :
    x*y*z∈Set.Icc (-2:ℝ) 2 := by
  have hs : (y+z)^2=x^2 := by rw [show y+z= -x by linarith only [h₀],neg_sq]
  have hl : x^2≤4 := by nlinarith only [hs,h₂,sq_nonneg (y-z)]
  have hh : -2≤x ∧ x≤2 := by constructor <;> nlinarith only [hl]
  have he : y*z=x^2-3 := by linarith only [hs,h₂]
  rw [mul_assoc,he]
  constructor
  · linarith only [mul_nonneg (show 0≤x+2 by linarith only [hh.1]) (sq_nonneg (x-1))]
  linarith only [mul_nonneg (sub_nonneg.mpr hh.2) (sq_nonneg (x+1))]

theorem bounded_deviation (h : Fixed D g y₀ α A) : deviation A∈Set.Icc (-2:ℝ) 2 := by
  obtain ⟨x,y,z,_,h₁,h₂,h₃⟩ := centered_cubic D g y₀ α h
  rw [h₃]
  exact bounded_product h₁ h₂

def gauge (v : ℚ) : Device := ⟨6,5+0,0,60+3*v^2,6⟩

theorem gauge_match (h : Fixed D g y₀ α A) (hv : 0≤v) :
    Match A (gauge v) ↔ (v:ℝ)≤|deviation A| := by
  have hn : (0:ℝ)≤v := by exact_mod_cast hv
  have hs := bounded_deviation D g y₀ α h
  have hu : (deviation A)^2≤4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)]
  rw [Match,gauge]
  dsimp only
  rw [sixth_readout D g y₀ α h,←sq_le_sq₀ hn (abs_nonneg _),sq_abs,abs_le]
  norm_num [offset,vertex]
  constructor
  · intro hx; linarith only [hx.1]
  intro hx
  constructor <;> linarith only [hx,hu,sq_nonneg (v:ℝ)]

end Kasumi.Condition.RealCenter
#print axioms Kasumi.Condition.RealCenter.bounded_product
#print axioms Kasumi.Condition.RealCenter.bounded_deviation
#print axioms Kasumi.Condition.RealCenter.gauge_match
