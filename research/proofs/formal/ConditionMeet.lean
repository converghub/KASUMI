import ConditionStrip
import ConditionDistinct

/-! The full list has a nonempty posterior concentrated at one product. -/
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

theorem strip_measures (m : ℕ) :
    MeasuredPrefix D g y₀ α tripleData (strip m) A ↔
    Fixed D g y₀ α A ∧ Match A gate ∧ Match A middle ∧
      ∀ i<m+2, Match A (guardAt m i) := by
  simp only [MeasuredPrefix,strip,List.forall_mem_cons,List.forall_mem_map,List.mem_range,Fixed]
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩

theorem strip_compatibility (m : ℕ) :
    MeasuredPrefix D g y₀ α tripleData (strip m) A ↔
    Fixed D g y₀ α A ∧ deviation A= -(lowC:ℝ) := by
  rw [strip_measures D g y₀ α]
  obtain ⟨hs,ht,h₁,hu,_⟩ := constants
  constructor
  · rintro ⟨h,hg,hm,hi⟩
    obtain ⟨hh,hc⟩ := middle_bounds D g y₀ α h hm
    obtain ⟨hl,hk⟩ := (gate_match D g y₀ α h hc).mp hg
    rw [abs_eq_max_neg,le_max_iff] at hh
    rcases hh with hp|hn
    · exact (complete_end D g y₀ α h ⟨hp,hk⟩ hi).elim
    exact ⟨h,le_antisymm (by linarith only [hn]) hl⟩
  rintro ⟨h,he⟩
  refine ⟨h,(gate_match D g y₀ α h (by linarith only [he,hs])).mpr ?_,
    middle_valid D g y₀ α h ?_ ?_,fun i hi => ?_⟩
  · rw [he]; exact ⟨le_rfl,by linarith only [h₁,hs]⟩
  · rw [he,abs_neg,abs_of_pos hs]
  · rw [he,abs_neg,abs_of_pos hs]; linarith only [ht]
  rw [guard_match D g y₀ α h,he]
  exact inactive_guards hi ⟨by linarith only [hs],by linarith only [hs]⟩

theorem strip_real (m : ℕ) :
    ∃ A : Train pairRange, MeasuredPrefix D g y₀ α tripleData (strip m) A ∧
      deviation A= -(lowC:ℝ) := by
  obtain ⟨hs,hu,_⟩ := constants
  obtain ⟨A,hA,he⟩ := realize_deviation D g y₀ α (c:=-(lowC:ℝ))
    (by constructor <;> linarith only [hs,hu])
  exact ⟨A,(strip_compatibility D g y₀ α m).mpr ⟨hA,he⟩,he⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.strip_measures
#print axioms Kasumi.Condition.strip_compatibility
#print axioms Kasumi.Condition.strip_real
