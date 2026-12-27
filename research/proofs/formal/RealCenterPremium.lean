import RealCenterOptimal
import RealCenterDevices

/-! All rational factors from one to two occur by varying only the displayed reading. One and the same history, error, origin, degree, time and clock apply. -/
namespace Kasumi.Condition.RealCenter
open Cut Fiber Filter Topology

open Buried Buried.Hermite PressureScan BuriedFV
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {A : Train pairRange} {c x y z K : ℝ} {k v : ℚ}

def gap (k : ℚ) := (488*k-486)/(243+k)

theorem range_gap (hk : k∈Set.Icc (1:ℚ) 2) : gap k∈Set.Icc (0:ℚ) 2 := by
  have hd : 0<243+k := by linarith only [hk.1]
  unfold gap
  rw [Set.mem_Icc,le_div_iff₀ hd,div_le_iff₀ hd]
  constructor <;> linarith only [hk.1,hk.2]

theorem calibrated_gap (hk : k∈Set.Icc (1:ℚ) 2) :
    max (2/2205) (108/(488-(gap k:ℝ))-108/490)=(k:ℝ)*(2/2205) := by
  have h₁ : (1:ℝ)≤k := by exact_mod_cast hk.1
  have hd : (0:ℝ)<243+k := by linarith only [h₁]
  have hx : 488-(gap k:ℝ)=119070/(243+k) := by
    simp only [gap,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat]
    field_simp
    ring
  rw [hx,div_div_eq_mul_div]
  have hh : 108*(243+(k:ℝ))/119070-108/490=(k:ℝ)*(2/2205) := by ring
  rw [hh,max_eq_right]
  linarith only [h₁]

theorem every_factor (hk : k∈Set.Icc (1:ℚ) 2) :
    ∃ f : Device, f.degree=6 ∧ f.time=0 ∧ f.origin=5 ∧ f.error=6 ∧
    ∀ K, (Attain D g y₀ α L hL (MeasuredPrefix (a:=pairRange) D g y₀ α tripleData [f])
      [tripleData.t] K ↔ 2/2205≤K) ∧
    (Physical D g y₀ α L hL (MeasuredPrefix (a:=pairRange) D g y₀ α tripleData [f])
      [tripleData.t] K ↔ (k:ℝ)*(2/2205)≤K) := by
  refine ⟨gauge (gap k),rfl,rfl,by norm_num [gauge],rfl,fun K =>
    ⟨ordinary D g y₀ α L hL (range_gap hk) K,?_⟩⟩
  rw [restricted D g y₀ α L hL (range_gap hk),calibrated_gap hk]

end Kasumi.Condition.RealCenter
#print axioms Kasumi.Condition.RealCenter.range_gap
#print axioms Kasumi.Condition.RealCenter.calibrated_gap
#print axioms Kasumi.Condition.RealCenter.every_factor
