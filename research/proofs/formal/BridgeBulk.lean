import BridgeChart
import BridgeAir
import BridgeExchange
import BridgeShock

/-! Pointwise solution on the two sides, with strict mixture entropy
production and an explicit temperature window. -/
noncomputable section
namespace Kasumi.Bridge
open Continuum EulerRay SlipClock Finset
attribute [local simp] last3

variable {s : Stream} {A c t : ℝ}

theorem solves_layer (h : Bracket s.T A (d t) (slip c t)) (V : ℝ) (x : X) :
    ∃ r, Coupled A (layer s V A (slip c)) t x r := by
  obtain ⟨hk,hh,_,hj,hf,hw⟩ := exchange h V t x
  have e := sources hf hj hw
  exact assemble h (air_solves s V t x) hk hh e.1 e.2

def production (A : ℝ) (q : Q) :=
  ∑ i, ContinuumEntropy.production material q (resistance A q) (conduct q) i

def drag (A : ℝ) (q : Q) := friction q (resistance A q)

theorem dissipation (h : Bracket s.T A (d t) (slip c t)) (V : ℝ) (x : X) :
    let q := layer s V A (slip c) t x
    (∀ i j, i ≠ j → 0 < conduct q i j) ∧
    (∀ i j, i ≠ j → theta q i ≠ theta q j) ∧
    drag A q = 2 * gain (d t) (slip c t) * slip c t ^ 2 ∧
    0 < drag A q ∧ 0 < production A q := by
  obtain ⟨hk,hh,ha,_,_,hw⟩ := exchange h V t x
  dsimp only [layer]
  have hu : drag A (cell (air s V t x) A (d t) (slip c t)) =
      2 * gain (d t) (slip c t) * slip c t ^ 2 := by
    rw [drag,friction,hw,Fin.sum_univ_three]
    simp
    ring
  have hv := hu.symm ▸ (show 0 < 2 * gain (d t) (slip c t) * slip c t ^ 2 from
    mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (gain_ge _ _)))
      (sq_pos_of_pos h.slip))
  refine ⟨ha,?_,hu,hv,ContinuumEntropy.strict material hk hh hv⟩
  intro i j hij
  rw [theta_eq h]
  have h₁ := h.bottom.ne
  have h₂ := h.top.ne
  have h₃ := (h.bottom.trans h.top).ne
  fin_cases i <;> fin_cases j <;>
    first | exact False.elim (hij rfl) | exact h₁ | exact h₁.symm | exact h₂ |
      exact h₂.symm | exact h₃ | exact h₃.symm

theorem gas_source (h : Bracket s.T A (d t) (slip c t)) (V : ℝ) (x : X) (m : Component) :
    rhs A 0 m (layer s V A (slip c) t x) = 0 := by
  obtain ⟨_,_,_,hj,hf,hw⟩ := exchange h V t x
  obtain ⟨hu,hv⟩ := sources hf hj hw
  cases m with
  | mass => rfl
  | momentum a => simp [rhs,layer,hu,transfer]
  | energy => simp [rhs,layer,hv]
  | entropy =>
    unfold layer
    simp only [rhs,ContinuumEntropy.production,hw,← show theta = temp material from rfl,hj]
    simp

def scale {N : ℝ} (hN : 1 < N) := (down N hN).T

theorem interval_pos {N : ℝ} (hN : 1 < N) : 0 < duration (scale hN) :=
  duration_pos ((by norm_num : (0:ℝ)<1/2).trans (temp_order hN).2)

theorem both {N : ℝ} (hN : 1 < N) (hc : c ≤ 1) (ht : 0 ≤ t) (hu : t ≤ duration (scale hN)) :
    Bracket (up N hN).T (scale hN) (d t) (slip c t) ∧
    Bracket (down N hN).T (scale hN) (d t) (slip c t) := by
  obtain ⟨ha,hb⟩ := temp_order hN
  exact ⟨window ha.ge (ha.le.trans hb.le) hc ht hu,window hb.le le_rfl hc ht hu⟩

end Kasumi.Bridge
#print axioms Kasumi.Bridge.solves_layer
#print axioms Kasumi.Bridge.dissipation
#print axioms Kasumi.Bridge.gas_source
#print axioms Kasumi.Bridge.interval_pos
#print axioms Kasumi.Bridge.both
