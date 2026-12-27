import PacketFinite

/-! Boolean input validation and total certificate generation using rational data. The index n is the pressure count minus two. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {m : ℕ}

structure Input (m : ℕ) where
  n : ℕ
  lo : ℚ
  hi : ℚ
  time : ℚ
  prob : Fin m → Channel ℚ

namespace Input
variable (I : Input m)
def B := I.lo+3
def D := (I.hi-I.lo)/4
def clock := 1/(32*(1+(I.lo+3)/(2*(I.lo-1))))
def ok := decide (1<I.lo ∧ I.lo<I.hi ∧ 0≤I.time ∧ I.time≤I.clock ∧
  ∀ i, 0≤(I.prob i).shift ∧ 0≤(I.prob i).error)
end Input

variable (I : Input m)
def domain (hi : I.ok=true) : Range :=
  ⟨I.lo,I.hi,by exact_mod_cast (of_decide_eq_true hi).1,
    by exact_mod_cast (of_decide_eq_true hi).2.1.le⟩

theorem open_domain (hi : I.ok=true) : (domain I hi).lo<(domain I hi).hi := by
  change (I.lo:ℝ)<I.hi
  exact_mod_cast (of_decide_eq_true hi).2.1

theorem data (hi : I.ok=true) :
    (I.B:ℝ)=base (domain I hi) ∧ (I.D:ℝ)=depthOf (domain I hi) ∧
    Valid (liftAll I.prob) ∧ (I.time:ℝ)∈Set.Icc (0:ℝ) (window (domain I hi)) := by
  have h₁ := (of_decide_eq_true hi).2.2
  have he : (I.clock:ℝ)=window (domain I hi) := by simp [Input.clock,domain,window,speed]
  refine ⟨by simp [Input.B,base,domain],by simp [Input.D,depthOf,domain],⟨?_,?_⟩,?_,
    by rw [←he];exact_mod_cast h₁.2.1⟩
  · intro i;change 0≤((I.prob i).shift:ℝ);exact_mod_cast (h₁.2.2 i).1
  · intro i;change 0≤((I.prob i).error:ℝ);exact_mod_cast (h₁.2.2 i).2
  exact_mod_cast h₁.1

theorem reaches (hi : I.ok=true) (r : ℚ) :
    Ends I.n I.B I.D I.time r I.prob := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := data I hi
  exact terminates h₁ h₂ h₃ h₄ r

def emit (r : ℚ) : Option (ℕ × ℚ) :=
  if hi : I.ok=true then
    some (start I.n I.B I.D I.time r I.prob (reaches I hi r))
  else none

def audit (r z : ℚ) : Option Ordering :=
  if I.ok then verify (I.n+2) I.B I.D I.time r I.prob z else none

theorem emits (hi : I.ok=true) (r : ℚ) :
    ∃ p, emit I r=some p ∧ audit I r p.2=
      some (heatOrder (I.n+1) I.B I.D I.time r I.prob) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := data I hi
  rw [emit,dif_pos hi]
  exact ⟨_,rfl,by rw [audit,if_pos hi];exact finite h₁ h₂ h₃ h₄ r _⟩

end Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.open_domain
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.data
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.reaches
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.emits
