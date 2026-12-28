import BridgePair

/-! All fifteen equations use the same layer. The right hand side
includes the power of the interphase forces. -/
noncomputable section
namespace Kasumi.Bridge
open Continuum EulerRay SlipClock Finset PhaseDrag

structure Coupled (A : ℝ) (u : Field) (t : ℝ) (x : X) (r : Slot → D → Rates D) : Prop where
  conservative : At material axis (u t x) (resistance A (u t x)) (conduct (u t x)) r
  derivatives : ∀ b i, Along (material i) (axis b)
    (fun s => Continuum.restrict u t x b s i) (coord t x b) (r b i)
  primitive : ∀ b i,
    DifferentiableAt ℝ (fun s => (Continuum.restrict u t x b s i).ρ) (coord t x b) ∧
    DifferentiableAt ℝ (fun s => (Continuum.restrict u t x b s i).p) (coord t x b)

def applied (A : ℝ) (q : Q) (i : D) (a : D) :=
  -(force (vel q) (resistance A q) i a)
def power (A : ℝ) (q : Q) (i : D) :=
  PhaseDrag.heat (vel q) (resistance A q) i - lap (conduct q) (theta q) i -
    PhaseAffine.dot (q i).v (force (vel q) (resistance A q) i)

theorem join {A t : ℝ} {u : Field} {x : X}
    (hk : Law (resistance A (u t x))) (hh : Law (conduct (u t x)))
    (h : ∀ i, ∃ r, Single (material i) (fun s y => u s y i) t x
      (applied A (u t x) i) (power A (u t x) i) r) :
    ∃ r, Coupled A u t x r := by
  choose r hr using h
  refine ⟨fun b i => r i b,⟨hk,hh,fun i => (hr i).mass,fun i => (hr i).momentum,
    fun i => (hr i).energy⟩,?_,?_⟩
  · rintro (_|b) i
    · exact (hr i).along none
    exact (hr i).along (some b)
  rintro (_|b) i
  · exact (hr i).reg none
  exact (hr i).reg (some b)

def transfer (z w : ℝ) : D → X :=
  ![0,fun a => tangent a * (gain z w*w),fun a => -(tangent a * (gain z w*w))]

theorem sources {s : Stream} {V A z w t : ℝ} {x : X}
    (hk : force (vel (cell (air s V t x) A z w))
      (resistance A (cell (air s V t x) A z w)) = transfer z w)
    (hq : lap (conduct (cell (air s V t x) A z w)) (theta (cell (air s V t x) A z w)) =
      ![0,A*z,-(A*z)])
    (hh : PhaseDrag.heat (vel (cell (air s V t x) A z w))
      (resistance A (cell (air s V t x) A z w)) = ![0,gain z w*w^2,gain z w*w^2]) :
    applied A (cell (air s V t x) A z w) = (fun i a => -(transfer z w i a)) ∧
    power A (cell (air s V t x) A z w) = ![0,-(A*z),A*z] := by
  constructor
  · funext i a
    rw [applied,hk]
  funext i
  rw [power,hk,hq,hh]
  fin_cases i <;>
    norm_num [cell,state,transfer,PhaseAffine.dot,Fin.sum_univ_three,tangent,last3] <;> ring

theorem assemble {s : Stream} {V A c t : ℝ} {x : X}
    (h : Bracket s.T A (d t) (slip c t))
    (ha : ∃ r, Single gas (air s V) t x 0 0 r)
    (hk : Law (resistance A (layer s V A (slip c) t x)))
    (hh : Law (conduct (layer s V A (slip c) t x)))
    (hf : applied A (layer s V A (slip c) t x) =
      fun i a => -(transfer (d t) (slip c t) i a))
    (he : power A (layer s V A (slip c) t x) = ![0,-(A*d t),A*d t]) :
    ∃ r, Coupled A (layer s V A (slip c)) t x r := by
  apply join hk hh
  intro i
  rw [hf,he]
  fin_cases i
  · change ∃ r, Single gas (air s V) t x (fun _ => -(0:ℝ)) 0 r
    rw [neg_zero]
    exact ha
  · have hp : 0 < thermalPair 1 A (d t) (slip c t) := by
      simpa [thermalPair,hot] using (h.positive.trans h.bottom).trans h.top
    have hr := member_solves liquid 1 A c t x (by norm_num) hp
    refine ⟨pairJet liquid 1 A (d t) (slip c t),?_⟩
    unfold member thermalPair at hr
    simp only [one_mul] at hr
    exact hr
  have hp : 0 < thermalPair (-1) A (d t) (slip c t) := by
    simpa [thermalPair,cold,sub_eq_add_neg] using h.positive
  have hr := member_solves solid (-1) A c t x (by norm_num) hp
  refine ⟨pairJet solid (-1) A (d t) (slip c t),?_⟩
  unfold member thermalPair at hr
  simp only [neg_one_mul,neg_neg,←sub_eq_add_neg] at hr
  simpa only [show ((fun i : D => i) ⟨2,by decide⟩) = 2 from rfl,transfer,last3,Matrix.cons_val_one,Matrix.cons_val_zero,neg_neg] using hr

end Kasumi.Bridge
#print axioms Kasumi.Bridge.join
#print axioms Kasumi.Bridge.sources
#print axioms Kasumi.Bridge.assemble
