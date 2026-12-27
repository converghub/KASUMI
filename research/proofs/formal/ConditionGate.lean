import ConditionUniform

/-! One outer shifted sixth moment and one centered sixth moment leave a singleton and a disjoint interval. -/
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

theorem gate_condition (hc : c≤2) :
    Inside farC (farC-highC) c ↔ c∈Set.Icc (-(lowC:ℝ)) highC := by
  obtain ⟨hs,_,h₁,_,h₂,hh,_,_⟩ := constants
  have hh' : (0:ℝ)≤farC+lowC := by linarith only [hs,h₁,h₂]
  have he : (((farC-highC:ℚ):ℝ))^2+breadth=((farC:ℝ)+lowC)^2 := by
    rw [breadth]; push_cast; ring
  rw [Inside,he,←sq_abs (c-(farC:ℝ)),sq_le_sq₀ (abs_nonneg _) hh',abs_le,
    abs_eq_max_neg,le_max_iff,Rat.cast_sub,Set.mem_Icc]
  constructor
  · rintro ⟨h|h,hv,hu⟩ <;> constructor <;> linarith only [h,hv,hu,hc,hh]
  rintro ⟨hl,hu⟩
  exact ⟨Or.inr (by linarith only [hu]),by linarith only [hl],by linarith only [hu,hs,h₁,h₂]⟩

theorem gate_match (h : Fixed D g y₀ α A) (hc : deviation A≤2) :
    Match A gate ↔ deviation A∈Set.Icc (-(lowC:ℝ)) highC := by
  have hd : (0:ℝ)≤((farC-highC:ℚ):ℝ) := by
    rw [Rat.cast_sub]
    exact sub_nonneg.mpr constants.2.2.2.2.1.le
  exact (slot_match D g y₀ α h hd _).trans (gate_condition hc)

theorem middle_match (h : Fixed D g y₀ α A) :
    Match A middle ↔ (lowC:ℝ)≤|deviation A| ∧ (deviation A)^2≤(lowC:ℝ)^2+breadth := by
  rw [middle,slot_match D g y₀ α h constants.1.le]
  have hz : vertex 0=0 := by norm_num [vertex]
  simp [Inside,hz]

theorem middle_bounds (h : Fixed D g y₀ α A) (hh : Match A middle) :
    (lowC:ℝ)≤|deviation A| ∧ deviation A≤2 := by
  obtain ⟨hm,hv⟩ := (middle_match D g y₀ α h).mp hh
  obtain ⟨_,_,_,_,_,_,_,ht⟩ := constants
  exact ⟨hm,by nlinarith only [hv,ht]⟩

theorem middle_valid (h : Fixed D g y₀ α A)
    (hl : (lowC:ℝ)≤|deviation A|) (hu : |deviation A|≤1) : Match A middle := by
  rw [middle_match D g y₀ α h]
  simpa [Inside] using easy_slot (q:=0) (by simpa using hl : (lowC:ℝ)≤|deviation A-(0:ℚ)|)
    (by simpa using hu)

end Kasumi.Condition
#print axioms Kasumi.Condition.gate_condition
#print axioms Kasumi.Condition.gate_match
#print axioms Kasumi.Condition.middle_match
#print axioms Kasumi.Condition.middle_bounds
#print axioms Kasumi.Condition.middle_valid
