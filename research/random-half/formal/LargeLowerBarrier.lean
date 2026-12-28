import LargeLowerRisk
import LargeLowerMeter

/-! A numerical nonexistence criterion obtained from the three level sets. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset

variable {I V E : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype E]
  {G : Net V E} {B : Finset V} {p q o t α β L F : ℕ} {C D δ : ℝ} {r : Finset I → V → ℝ}

theorem barrier (hC : 0 ≤ C) (hD : D ≤ 2*C)
    (hr : OneSign r) (hn : Fintype.card I = p+q) (ho : p+q=o+o)
    (hp : 2*t ≤ p) (hq : 2*t ≤ q) (hm : 2*t ≤ o)
    (ha : Plate G B r p C δ) (hb : Plate G B r q (-C) δ) (hc : Plate G B r o 0 δ)
    (hα : 0 < α) (hh : Odds.verify p q o t α β L F = true)
    (hnum : F*(D+(2*C-D)*δ) < L*C) :
    ¬ RandomCan G B (2*t) D := by
  intro h
  obtain ⟨u,v,h0,he⟩ := Odds.certified hp hq hm ho hα hh
  have ht := slice_risk h hC hD hr hn hp hq hm ha hb hc u v
  have h1 := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) F)
  have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he : (↑(_ : ℕ) : ℝ) ≤ ↑(_ : ℕ)) hC
  have h3 := mul_lt_mul_of_pos_left hnum (Nat.cast_pos.mpr h0)
  rw [Nat.cast_mul,Nat.cast_mul] at h2
  linarith only [h1,h2,h3]

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.barrier
