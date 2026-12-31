import quad_numeric_odd

/-! Three angle subtractions suffice for arbitrary nonnegative input.
Reflection covers negative input without any evaluation of pi. -/

namespace Kasumi.Quadrature.Numeric

def turn (r : ℚ) := (r-1/2)/(1+r/2)

def crop (r : ℚ) : ℕ × ℚ :=
  if r ≤ 1/4 then (0,r) else
  let u := turn r
  if u ≤ 1/4 then (1,u) else
  let v := turn u
  if v ≤ 1/4 then (2,v) else (3,turn v)

theorem turn_spec {r : ℚ} (hr : 1/4 < r) :
    Real.arctan r = Real.arctan (1/2) + Real.arctan (turn r:ℝ) := by
  have hn : (0:ℝ) ≤ r := Rat.cast_nonneg.mpr (by linarith)
  have h := Real.arctan_add (x:=(r:ℝ)) (y:=-(1/2)) (by linarith)
  rw [Real.arctan_neg] at h
  unfold turn
  push_cast
  rw [show 1+(r:ℝ)/2 = 1-(r:ℝ)* -(1/2) by ring, sub_eq_add_neg (r:ℝ), ← h]
  ring

theorem turn_first {r : ℚ} (hr : 1/4 < r) : -(1/4) ≤ turn r ∧ turn r ≤ 2 := by
  have hd : 0 < 1 + r/2 := by linarith
  rw [turn,le_div_iff₀ hd,div_le_iff₀ hd]
  constructor <;> linarith

theorem turn_second {r : ℚ} (hr : 1/4 < r) (h : r ≤ 2) : turn r ≤ 3/4 := by
  rw [turn,div_le_iff₀ (by linarith)]
  linarith

theorem turn_last {r : ℚ} (hr : 1/4 < r) (h : r ≤ 3/4) : turn r ≤ 1/4 := by
  rw [turn,div_le_iff₀ (by linarith)]
  linarith

theorem crop_spec {r : ℚ} (hr : 0 ≤ r) :
    (crop r).1 ≤ 3 ∧ |(crop r).2| ≤ 1/4 ∧
    Real.arctan r = ((crop r).1:ℝ)*Real.arctan (1/2) + Real.arctan ((crop r).2:ℝ) := by
  dsimp [crop]
  split
  · rename_i hc
    exact ⟨by norm_num,by simpa [abs_of_nonneg hr] using hc,by simp⟩
  rename_i hn
  have h₁ := lt_of_not_ge hn
  obtain ⟨l₁,u₁⟩ := turn_first h₁
  split
  · rename_i hc
    refine ⟨by norm_num,abs_le.mpr ⟨l₁,hc⟩,?_⟩
    simpa using turn_spec h₁
  rename_i hm
  have h₂ := lt_of_not_ge hm
  have l₂ := (turn_first h₂).1
  have u₂ := turn_second h₂ u₁
  split
  · rename_i hc
    refine ⟨by norm_num,abs_le.mpr ⟨l₂,hc⟩,?_⟩
    dsimp
    linarith [turn_spec h₁,turn_spec h₂]
  rename_i hh
  have h₃ := lt_of_not_ge hh
  refine ⟨by norm_num,abs_le.mpr ⟨(turn_first h₃).1,turn_last h₃ u₂⟩,?_⟩
  dsimp
  linarith [turn_spec h₁,turn_spec h₂,turn_spec h₃]

/-- A shared approximation to arctan(1/2) can be reused for an entire grid. -/
def reduced (c r : ℚ) (j : ℕ) : ℚ :=
  let v := crop r
  (v.1:ℚ)*c + residual v.2 j

theorem four_quanta (j : ℕ) : 4 * quantum (j+3) = quantum (j+1) := by
  linarith [quantum_succ (j+1),quantum_succ (j+2)]

theorem reduced_spec {r c : ℚ} {j : ℕ} (hr : 0 ≤ r)
    (hc : |Real.arctan (1/2) - c| ≤ quantum (j+3)) :
    |Real.arctan r - reduced c r j| ≤ quantum (j+1) := by
  obtain ⟨hu,hv,he⟩ := crop_spec hr
  have hn : ((crop r).1:ℝ) ≤ 3 := by exact_mod_cast hu
  have hp : 0 ≤ ((crop r).1:ℝ) := by positivity
  dsimp [reduced]
  push_cast
  rw [he, add_sub_add_comm, ← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hp,← four_quanta]
  refine (add_le_add (mul_le_mul hn hc (abs_nonneg _) (by norm_num)) (residual_spec j hv)).trans_eq ?_
  ring

def intervalAngle (c r : ℚ) (j : ℕ) : ℚ :=
  if 0 ≤ r then down (j+1) (reduced c r j) else -down (j+1) (reduced c (-r) j)

theorem intervalAngle_spec (r : ℚ) {c : ℚ} {j : ℕ}
    (hc : |Real.arctan (1/2) - c| ≤ quantum (j+3)) :
    |Real.arctan r - intervalAngle c r j| ≤ 1 / (2:ℝ)^j := by
  unfold intervalAngle
  split
  · rename_i hr
    exact down_half j (reduced_spec hr hc)
  rename_i hr
  have h := down_half j (reduced_spec (neg_nonneg.mpr (le_of_not_ge hr)) hc)
  rw [Rat.cast_neg,Real.arctan_neg,sub_eq_add_neg,← neg_add,abs_neg] at h
  rw [Rat.cast_neg,sub_neg_eq_add]
  exact h

/-- Pointwise dyadic arctangent, with at most three applications of turn. -/
def angle (r : ℚ) (j : ℕ) : ℚ :=
  if r = 0 then 0 else intervalAngle (reference j) r j

theorem angle_spec (r : ℚ) (j : ℕ) :
    |Real.arctan (r:ℝ) - (angle r j:ℝ)| ≤ 1 / (2:ℝ)^j := by
  unfold angle
  split
  · rename_i h
    rw [h,Rat.cast_zero,Real.arctan_zero,sub_self,abs_zero]
    positivity
  exact intervalAngle_spec r (reference_spec j)

theorem angle_zero (j : ℕ) : angle 0 j = 0 := by simp [angle]

end Kasumi.Quadrature.Numeric

#print axioms Kasumi.Quadrature.Numeric.turn_spec
#print axioms Kasumi.Quadrature.Numeric.turn_first
#print axioms Kasumi.Quadrature.Numeric.turn_second
#print axioms Kasumi.Quadrature.Numeric.turn_last
#print axioms Kasumi.Quadrature.Numeric.crop_spec
#print axioms Kasumi.Quadrature.Numeric.four_quanta
#print axioms Kasumi.Quadrature.Numeric.reduced_spec
#print axioms Kasumi.Quadrature.Numeric.intervalAngle_spec
#print axioms Kasumi.Quadrature.Numeric.angle_spec
#print axioms Kasumi.Quadrature.Numeric.angle_zero
