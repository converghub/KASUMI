import ImpactRangeImage
import ImpactConePrice
import ImpactSurveyProtocol

/-! A linear chart of the five physically attainable channels. One transformed coordinate may vanish even when all five heat integrals are positive. -/
namespace Kasumi.Impact.Port.Hull
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

variable {x z : Heat} {T : ℝ} {n p : ℕ}


def strict : Fin 5 → ℚ := ![1,1,0,1,1]

noncomputable def encode (x : Heat) : Heat :=
  ![x 0,x 1,2*x 3-7*x 2,7*x 2-x 3,x 4]

noncomputable def decode (z : Heat) : Heat :=
  ![z 0,z 1,(z 2+2*z 3)/7,z 2+z 3,z 4]

theorem decode_encode (x : Heat) : decode (encode x) = x := by
  ext i
  fin_cases i <;> simp [decode,encode] <;> ring

theorem encode_decode (z : Heat) : encode (decode z) = z := by
  ext i
  fin_cases i <;> simp [decode,encode] <;> ring

theorem strict_nonnegative (j : Fin 5) : 0 ≤ strict j := by fin_cases j <;> norm_num [strict]

theorem pattern_iff :
    Pattern (liftV ℝ strict) z ↔ 0 < z 0 ∧ 0 < z 1 ∧ 0 ≤ z 2 ∧ 0 < z 3 ∧ 0 < z 4 := by
  constructor
  · intro h
    exact ⟨(h 0).2 (by change (0:ℝ)<↑(1:ℚ); norm_num),(h 1).2 (by change (0:ℝ)<↑(1:ℚ); norm_num),
      (h 2).1,(h 3).2 (by change (0:ℝ)<↑(1:ℚ); norm_num),(h 4).2 (by change (0:ℝ)<↑(1:ℚ); norm_num)⟩
  rintro ⟨h₀,h₁,h₂,h₃,h₄⟩ i
  fin_cases i
  · exact ⟨h₀.le,fun _ => h₀⟩
  · exact ⟨h₁.le,fun _ => h₁⟩
  · exact ⟨h₂,by norm_num [liftV,strict]⟩
  · exact ⟨h₃.le,fun _ => h₃⟩
  · exact ⟨h₄.le,fun _ => h₄⟩

theorem chart :
    Pattern (liftV ℝ strict) (encode x) ↔ Admissible x := by
  rw [pattern_iff]
  change (0 < x 0 ∧ 0 < x 1 ∧ 0 ≤ 2*x 3-7*x 2 ∧ 0 < 7*x 2-x 3 ∧ 0 < x 4) ↔ _
  rw [sub_nonneg,sub_pos]
  constructor
  · rintro ⟨h₀,h₁,h₂,h₃,h₄⟩
    exact ⟨h₀,h₁,by linarith,h₂,h₃,h₄⟩
  rintro ⟨h₀,h₁,_,h₂,h₃,h₄⟩
  exact ⟨h₀,h₁,h₂,h₃,h₄⟩

theorem charts : Admissible (decode z) ↔ Pattern (liftV ℝ strict) z := by
  rw [← chart,encode_decode]

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.decode_encode
#print axioms Kasumi.Impact.Port.Hull.encode_decode
#print axioms Kasumi.Impact.Port.Hull.strict_nonnegative
#print axioms Kasumi.Impact.Port.Hull.pattern_iff
#print axioms Kasumi.Impact.Port.Hull.chart
#print axioms Kasumi.Impact.Port.Hull.charts
