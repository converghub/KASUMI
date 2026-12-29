import BridgeWindow

/-! The measured history contains even the *individual* phase total energies.
The split between thermal and relative kinetic energy is unresolved. -/
noncomputable section
namespace Kasumi.Bridge
open Continuum EulerRay SlipClock Set

structure Reading where
  gasState : NormalTrace.State D
  densities : X
  energies : X
  momentum : X

def read (q : Q) : Reading :=
  ⟨q 0,fun i => (q i).ρ,fun i => FrontHeat.E (material i) (q i),Continuum.momentum q⟩

theorem cell_read {s : Stream} {A z w : ℝ} (h : Bracket s.T A z w)
    (V t : ℝ) (x : X) :
    let a := air s V t x
    read (cell a A z w) = ⟨a,![s.ρ,1,1],
      ![FrontHeat.E gas a,A+3/4+A*z+liquid.pInf,A+3/4-A*z+solid.pInf],
      fun j => s.ρ * a.v j⟩ := by
  have hh := (h.positive.trans h.bottom).trans h.top
  simp only [read, Reading.mk.injEq]
  refine ⟨rfl,?_,?_,?_⟩
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i
    · rfl
    · change FrontHeat.E liquid (state liquid 0 tangent (hot A z w) w) = A+3/4+A*z+liquid.pInf
      rw [energy_eq tangent_unit,densityE,show keep (hot A z w) = _ from if_pos hh]
      norm_num [massOf,hot,liquid,Fin.ext_iff]
      ring
    change FrontHeat.E solid (state solid 0 tangent (cold A z w) (-w)) = A+3/4-A*z+solid.pInf
    rw [energy_eq tangent_unit,densityE,show keep (cold A z w) = _ from if_pos h.positive]
    norm_num [massOf,cold,solid,Fin.ext_iff]
    ring
  funext j
  norm_num [momentum,cell,Fin.sum_univ_three,last3,state,massOf,air]

def cumulative (A : ℝ) (u : Field) (t : ℝ) (x : X) :=
  ∫ s in (0:ℝ)..t, drag A (u s x)

def data (A : ℝ) (u : Field) :=
  (u 0,fun t : Icc 0 (duration A) => fun x => read (u t.val x))

variable {N : ℝ} (hN : 1 < N) (V : ℝ) {c e t : ℝ}

theorem same_data (hc : c ≤ 1) (he : e ≤ 1) :
    data (scale hN) (joined hN V c) = data (scale hN) (joined hN V e) := by
  unfold data
  congr 1
  · funext x
    simp only [joined,left,right,layer,slip_zero c hc,slip_zero e he]
  funext t x
  have a := both hN hc t.property.1 t.property.2
  have b := both hN he t.property.1 t.property.2
  unfold joined left right layer
  split
  · rw [cell_read a.1,cell_read b.1]
  rw [cell_read a.2,cell_read b.2]

theorem active (hc : c ≤ 1) (ht : t ∈ Icc 0 (duration (scale hN))) (x : X) :
    let q := joined hN V c t x
    (∀ i j, i ≠ j → 0 < conduct q i j) ∧
    (∀ i j, i ≠ j → theta q i ≠ theta q j) ∧
    drag (scale hN) q = 2 * gain (d t) (slip c t) * slip c t ^ 2 ∧
    0 < drag (scale hN) q ∧ 0 < production (scale hN) q := by
  obtain ⟨a,b⟩ := both hN hc ht.1 ht.2
  unfold joined
  split
  · exact dissipation a V x
  exact dissipation b V x

def amount (c t : ℝ) := 1 - slip c t ^ 2

theorem measured (hc : c ≤ 1) (ht : t ∈ Icc 0 (duration (scale hN))) (x : X) :
    cumulative (scale hN) (joined hN V c) t x = amount c t := by
  have hg : 2 * cumulative (scale hN) (joined hN V c) t x = accumulated (slip c t) := by
    rw [cumulative,← intervalIntegral.integral_const_mul,← SlipClock.integral c t hc]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro s hs
    dsimp only
    rw [(active hN V hc ⟨hs.1,hs.2.trans ht.2⟩ x).2.2.1]
    ring
  unfold accumulated at hg
  unfold amount
  linarith only [hg]

theorem separation (ht : 0 < t) (hu : t ≤ duration (scale hN)) (x : X) :
    cumulative (scale hN) (joined hN V 0) t x <
      cumulative (scale hN) (joined hN V 1) t x := by
  rw [measured hN V zero_le_one ⟨ht.le,hu⟩,measured hN V le_rfl ⟨ht.le,hu⟩]
  have h := heat_gap t ht
  unfold accumulated at h
  unfold amount
  linarith only [h]

end Kasumi.Bridge
#print axioms Kasumi.Bridge.cell_read
#print axioms Kasumi.Bridge.same_data
#print axioms Kasumi.Bridge.active
#print axioms Kasumi.Bridge.measured
#print axioms Kasumi.Bridge.separation
