import BuriedWeakRecovery

/-! A computable consistency check and exact feasible interval in the measured coordinate. No probability distribution on the errors is needed. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

variable (a : Range) (L : I → ℝ) (i : I) (s ε : ℝ)

def lowData := max (output L i a.lo) (s-ε)
def highData := min (output L i a.hi) (s+ε)
def compatible := lowData a L i s ε ≤ highData a L i s ε
def midData := (lowData a L i s ε + highData a L i s ε)/2
def jointRadius := (highData a L i s ε - lowData a L i s ε)/2
def feasible (p : ℝ) := Admits a p ∧ |s-output L i p| ≤ ε

theorem output_strict : StrictMono (output L i) := by
  intro p q h
  have hj := SlipShock.j_pos i
  unfold output
  gcongr

theorem feasible_char (p : ℝ) :
    feasible a L i s ε p ↔
      output L i p ∈ Icc (lowData a L i s ε) (highData a L i s ε) := by
  simp only [feasible,Admits,mem_Icc,lowData,highData,max_le_iff,le_min_iff,
    (output_strict L i).le_iff_le,abs_le]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨⟨h₁,by linarith⟩,h₂,by linarith⟩
  rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  exact ⟨⟨h₁,h₃⟩,by linarith,by linarith⟩

theorem feasible_decode {d : ℝ}
    (hd : d ∈ Icc (lowData a L i s ε) (highData a L i s ε)) :
    feasible a L i s ε (fromSignal L i d) := by
  rw [feasible_char,output_left]
  exact hd

theorem feasibility :
    compatible a L i s ε ↔ ∃ p, feasible a L i s ε p := by
  constructor
  · intro h
    exact ⟨_,feasible_decode a L i s ε (left_mem_Icc.mpr h)⟩
  rintro ⟨p,h⟩
  have hp := (feasible_char a L i s ε p).mp h
  exact hp.1.trans hp.2

theorem radius_le :
    jointRadius a L i s ε ≤ min ε (j i*(a.hi-a.lo)/4) := by
  unfold jointRadius lowData highData
  have h₁ := min_le_left (output L i a.hi) (s+ε)
  have h₂ := le_max_left (output L i a.lo) (s-ε)
  have h₃ := min_le_right (output L i a.hi) (s+ε)
  have h₄ := le_max_right (output L i a.lo) (s-ε)
  have hv : output L i a.hi-output L i a.lo = j i*(a.hi-a.lo)/2 := by
    unfold output
    ring
  exact le_min (by linarith) (by linarith)

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.output_strict
#print axioms Kasumi.BuriedWeak.feasible_char
#print axioms Kasumi.BuriedWeak.feasible_decode
#print axioms Kasumi.BuriedWeak.feasibility
#print axioms Kasumi.BuriedWeak.radius_le
