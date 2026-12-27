import ConditionAbsolute
import ConditionUncovered

/-! No bounded-size sublist preserves even an absolute accuracy of 1/20,000. All readings can have the same time, degree and fixed positive error radius. -/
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

theorem escape_gap (hf : f∈strip m) :
    ∃ c, Escapes D g y₀ α m f c ∧ c∈Set.Icc (-1:ℝ) 1 ∧ (lowC:ℝ)≤|c+lowC| := by
  obtain ⟨hs,ht,_,hu,_⟩ := constants
  rcases strip_iff.mp hf with rfl|rfl|⟨i,hi,rfl⟩
  · refine ⟨_,remove_gate D g y₀ α m,?_,?_⟩
    · constructor <;> linarith only [hs,ht]
    rw [abs_of_nonpos (by linarith only [hs] : -2*(lowC:ℝ)+lowC≤0)]
    linarith
  · exact ⟨_,remove_middle D g y₀ α m,by norm_num,by rw [zero_add,abs_of_pos hs]⟩
  obtain ⟨h₁,h₂⟩ := center_bound hi
  refine ⟨_,remove_guard D g y₀ α hi,?_,?_⟩
  · constructor <;> linarith only [hs,hu,h₁,h₂]
  exact (show (lowC:ℝ)≤summit (totalIndex m) (m+i)+lowC from
    by linarith only [hs,h₁]).trans (le_abs_self _)

theorem losing_one {K : ℝ} (hf : f∈strip m) (hp : P⊆strip m) (hn : f∉P)
    (h : AccuracyFor D g y₀ α L hL P K) : 1/20000<K := by
  obtain ⟨O,hh⟩ := h
  obtain ⟨A,hA,hz⟩ := strip_real D g y₀ α m
  have hx : MeasuredPrefix D g y₀ α tripleData P A :=
    ⟨hA.1,hA.2.1,fun b hb => hA.2.2 b (hp hb)⟩
  obtain ⟨c,⟨B,hB,he,hb⟩,hc,hu⟩ := escape_gap D g y₀ α hf
  have hy : MeasuredPrefix D g y₀ α tripleData P B :=
    ⟨hB.1,hB.2,fun b hv => hb b (hp hv) fun he => hn (he ▸ hv)⟩
  have h₁ := shock_within D g y₀ α L hL hx (hh A hx)
  have h₂ := shock_within D g y₀ α L hL hy (hh B hy)
  rw [hz,←sub_eq_add_neg,abs_sub_comm] at h₁
  rw [he] at h₂
  have ht := (absolute_separation hc hu).trans_le ((abs_sub_le _ O.shock _).trans
    (add_le_add h₂ h₁))
  linarith only [ht]

theorem uniform_loss {K : ℝ} (hp : P⊆strip m) (hn : P.length<m+4)
    (h : AccuracyFor D g y₀ α L hL P K) : 1/20000<K := by
  by_contra! hh
  have hs : strip m⊆P := fun _ hf =>
    of_not_not (fun he => not_lt.mpr hh (losing_one D g y₀ α L hL hf hp he h))
  have hv := ((strip_distinct m).subperm hs).length_le
  rw [strip_length] at hv
  exact not_le.mpr hn hv

end Kasumi.Condition
#print axioms Kasumi.Condition.escape_gap
#print axioms Kasumi.Condition.losing_one
#print axioms Kasumi.Condition.uniform_loss
