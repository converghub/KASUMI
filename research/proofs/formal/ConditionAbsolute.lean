import ConditionMeet

/-! A fixed numerical gap in the six-component loss, independent of list length and of the omitted reading. -/
namespace Kasumi.Condition
open Buried Buried.Hermite PressureScan

variable {m i j : ℕ}

variable {P : List Device} {l u x y z d : ℝ}

variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

variable {A : Train pairRange}

variable {c : ℝ} {r δ q : ℚ}

variable {P : List Device} {f : Device}
variable {Z : List Device}

theorem absolute_separation (hc : c∈Set.Icc (-1:ℝ) 1) (hn : (lowC:ℝ)≤|c+lowC|) :
    2*(1/20000:ℝ) < |108/(488+c)-108/(488-(lowC:ℝ))| := by
  obtain ⟨hs,ht,_⟩ := constants
  have hp : 0<488+c := by linarith only [hc.1]
  have hq : 0<488-(lowC:ℝ) := by linarith only [ht]
  have he : 108/(488+c)-108/(488-(lowC:ℝ))=
      -(108*(c+lowC)/((488+c)*(488-lowC))) := by field_simp;ring
  rw [he,abs_neg,abs_div,abs_of_pos (mul_pos hp hq),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<108)]
  have hu : (488+c)*(488-lowC)≤489*489 :=
    mul_le_mul (by linarith only [hc.2]) (by linarith only [hs]) hq.le (by norm_num)
  have hh : 2*(1/20000:ℝ)<108*lowC/(489*489) := by norm_num [lowC,vertex]
  exact hh.trans_le (div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left hn (by norm_num)) (mul_pos hp hq) hu)

theorem uniform_exact (m : ℕ) : AccuracyFor D g y₀ α L hL (strip m) 0 := by
  let H : List ℝ := [tripleData.t]
  refine ⟨BuriedFV.assemble pairRange 3 H (108/(488-lowC))
    (caloric pairRange 3 tripleData.s H.sum (realRow tripleData.raw)) (BuriedFV.changeExact pairRange H.sum),
    fun A hA => ?_⟩
  obtain ⟨ha,hz⟩ := (strip_compatibility D g y₀ α m).mp hA
  have ht := wide_measure D g y₀ α triple_basis ha.1 ha.2
  refine (joint_value D g y₀ α L hL triple_basis.length triple_basis.sample
    triple_clock ht 0 (108/(488-lowC))).mpr ?_
  rw [fixed_shock D g y₀ α L hL ha,hz,←sub_eq_add_neg,sub_self,abs_zero]

end Kasumi.Condition
#print axioms Kasumi.Condition.absolute_separation
#print axioms Kasumi.Condition.uniform_exact
