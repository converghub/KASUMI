import ConditionStrip
import ConditionDistinct

/-! Removing any single channel admits a train separated from the nominal product by an absolute constant, independent of the number of channels. -/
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

def Escapes (m : ℕ) (f : Device) (c : ℝ) :=
  ∃ A, Fixed D g y₀ α A ∧ deviation A=c ∧ ∀ b∈strip m, b≠f → Match A b

theorem remove_gate (m : ℕ) : Escapes D g y₀ α m gate (-2*(lowC:ℝ)) := by
  obtain ⟨hs,ht,_⟩ := constants
  obtain ⟨A,h,he⟩ := realize_deviation D g y₀ α (c:=-2*(lowC:ℝ))
    (by constructor <;> linarith only [hs,ht])
  refine ⟨A,h,he,fun b hb hn => ?_⟩
  rcases (strip_iff.mp hb).resolve_left hn with rfl|⟨i,hi,rfl⟩
  · apply middle_valid D g y₀ α h <;>
      rw [he,abs_of_nonpos (by linarith only [hs] : -2*(lowC:ℝ)≤0)] <;> linarith only [hs,ht]
  rw [guard_match D g y₀ α h,he]
  exact inactive_guards hi ⟨le_rfl,by linarith only [hs]⟩

theorem remove_middle (m : ℕ) : Escapes D g y₀ α m middle 0 := by
  obtain ⟨hs,_,h₁,_,_⟩ := constants
  obtain ⟨A,h,he⟩ := realize_deviation D g y₀ α (c:=0) (by norm_num)
  refine ⟨A,h,he,fun b hb hn => ?_⟩
  rcases strip_iff.mp hb with rfl|rfl|⟨i,hi,rfl⟩
  · rw [gate_match D g y₀ α h (by linarith only [he]),he]
    constructor <;> linarith only [hs,h₁]
  · exact (hn rfl).elim
  rw [guard_match D g y₀ α h,he]
  exact inactive_guards hi ⟨by linarith only [hs],le_rfl⟩

theorem remove_guard (hi : i<m+2) :
    Escapes D g y₀ α m (guardAt m i) (summit (totalIndex m) (m+i)) := by
  obtain ⟨hs,_,_,ht,_⟩ := constants
  obtain ⟨hl,hu⟩ := center_bound hi
  obtain ⟨A,h,he⟩ := realize_deviation D g y₀ α (c:=(summit (totalIndex m) (m+i):ℝ))
    (by constructor <;> linarith only [hs,hl,hu,ht])
  refine ⟨A,h,he,fun b hb hn => ?_⟩
  rcases strip_iff.mp hb with rfl|rfl|⟨j,hj,rfl⟩
  · rw [gate_match D g y₀ α h (by linarith only [he,hu,ht]),he]
    exact ⟨by linarith only [hl,hs],hu⟩
  · apply middle_valid D g y₀ α h <;>
      rw [he,abs_of_pos (hs.trans_le hl)] <;> linarith only [hl,hu,ht]
  rw [guard_match D g y₀ α h,he]
  have hv := misses_others (index_valid hi) (index_valid hj) fun hh =>
    hn (congrArg (guardAt m) (Nat.add_left_cancel hh.symm))
  exact easy_slot hv.1 hv.2

end Kasumi.Condition
#print axioms Kasumi.Condition.remove_gate
#print axioms Kasumi.Condition.remove_middle
#print axioms Kasumi.Condition.remove_guard
