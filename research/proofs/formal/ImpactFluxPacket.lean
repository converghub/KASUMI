import ImpactFluxAccumulator

/-! Integer comparisons of rational estimates with proposed endpoints. The only divisions in the specification occur after coercion to real numbers. -/
namespace Kasumi.Impact.CubicFlux.Certificate
open Set

variable {α w t q : ℚ} {n : ℕ}


structure Packet where
  den : ℤ
  cost : ℤ

def packet (α w : ℚ) (n : ℕ) (t : ℚ) : Packet :=
  let z := accum α w n
  let h := (t.den:ℤ)*w.den-t.num*w.num
  ⟨(z.den:ℤ)*w.den*h,
   ((w.den:ℤ)-w.num)*((z.total:ℤ)*h+(z.next:ℤ)*t.den*w.den)⟩

theorem num (q : ℚ) : (q.num:ℝ) = (q:ℝ)*q.den := by
  rw [Rat.cast_def,div_mul_cancel₀ _ (by exact_mod_cast q.den_pos.ne')]

theorem packet_pos (hw : w ∈ Ioo (0:ℚ) 1) (ht : t ∈ Icc (0:ℚ) 1) (α : ℚ) (n : ℕ) :
    0 < ((packet α w n t).den:ℝ) := by
  have h₁ : (0:ℝ) < t.den := by exact_mod_cast t.den_pos
  have h₂ : (0:ℝ) < w.den := by exact_mod_cast w.den_pos
  have h₃ : (0:ℝ) < (accum α w n).den := by exact_mod_cast denominator α w n
  have hz : (0:ℝ) < 1-(t:ℝ)*w := denom_pos
    (show (t:ℝ) ∈ Icc (0:ℝ) 1 from ⟨by exact_mod_cast ht.1,by exact_mod_cast ht.2⟩)
    (show (w:ℝ) ∈ Ico (0:ℝ) 1 from ⟨by exact_mod_cast hw.1.le,by exact_mod_cast hw.2⟩)
  simp only [packet]
  push_cast
  rw [num,num]
  apply mul_pos (by positivity)
  linarith only [mul_pos (mul_pos h₁ h₂) hz]

theorem packet_sound (ha : 0 ≤ α) (hw : w ∈ Ioo (0:ℚ) 1) (ht : t ∈ Icc (0:ℚ) 1) (n : ℕ) :
    let p := packet α w n t
    estimate α n t w = 3-(p.cost:ℝ)/p.den := by
  have h₁ : (0:ℝ) < t.den := by exact_mod_cast t.den_pos
  have h₂ : (0:ℝ) < w.den := by exact_mod_cast w.den_pos
  have hz := denom_pos
    (show (t:ℝ) ∈ Icc (0:ℝ) 1 from ⟨by exact_mod_cast ht.1,by exact_mod_cast ht.2⟩)
    (show (w:ℝ) ∈ Ico (0:ℝ) 1 from ⟨by exact_mod_cast hw.1.le,by exact_mod_cast hw.2⟩)
  dsimp only [estimate]
  congr 1
  rw [eq_div_iff (packet_pos hw ht α n).ne']
  dsimp only [packet]
  push_cast
  have he := accumulator ha hw.1.le n
  rw [he.1,he.2,num,num]
  field_simp
  ring

end Kasumi.Impact.CubicFlux.Certificate
#print axioms Kasumi.Impact.CubicFlux.Certificate.num
#print axioms Kasumi.Impact.CubicFlux.Certificate.packet_pos
#print axioms Kasumi.Impact.CubicFlux.Certificate.packet_sound
