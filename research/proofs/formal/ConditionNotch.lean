import ConditionCubicMoment

/-! The cap is one noisy cubic channel. Each sixth-order reading excludes an open interval of half-width δ about a selected center, allowing exact endpoint equality. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {P : List Device} {l u x y z d : ℝ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

variable {A : Train pairRange}

variable {c : ℝ} {r δ q : ℚ}

def lid (q : ℚ) : Device := ⟨3,5,0,3*q/2,3*q/2⟩
def notch (δ r : ℚ) : Device :=
  ⟨6,5+r,0,offset r+3*(1+δ^2)/2,3*(1-δ^2)/2⟩

theorem lid_iff (h : Fixed D g y₀ α A) (q : ℚ) :
    Match A (lid q) ↔ deviation A∈Set.Icc (0:ℝ) q := by
  simp only [Match,lid,Rat.cast_ofNat,cubic_readout D g y₀ α h,Rat.cast_div,Rat.cast_mul,
    Set.mem_Icc,abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem notch_iff (h : Fixed D g y₀ α A) (hd : 0≤δ) (r : ℚ) :
    Match A (notch δ r) ↔ |deviation A-vertex r|∈Set.Icc (δ:ℝ) 1 := by
  have hh : (0:ℝ)≤δ := by exact_mod_cast hd
  rw [Match,notch]
  dsimp only
  rw [sixth_readout D g y₀ α h,Set.mem_Icc,←sq_le_sq₀ hh (abs_nonneg _),
    ←sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1),sq_abs,abs_le]
  push_cast
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem below_notch {v e : ℝ} (hh : e≤|c-v|) (hc : c<v+e) : c≤v-e := by
  rw [abs_eq_max_neg,le_max_iff] at hh
  rcases hh with h|h <;> linarith only [h,hc]

end Kasumi.Condition
#print axioms Kasumi.Condition.lid_iff
#print axioms Kasumi.Condition.notch_iff
#print axioms Kasumi.Condition.below_notch
