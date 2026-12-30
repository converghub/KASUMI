import ImpactFluxPacket

/-! A residual score for each reported endpoint. Checks of both strict and non-strict inequalities reduce to integer signs. -/
namespace Kasumi.Impact.CubicFlux.Certificate
open Set

variable {α w t q : ℚ} {n : ℕ}


def score (p : Packet) (q : ℚ) := (3*p.den-p.cost)*q.den-p.den*q.num

def pace (α : ℚ) (n : ℕ) : ℚ := (2+(n+1:ℚ)*α)/(n+4:ℚ)

def lo (α w : ℚ) (n : ℕ) := packet α w n (max α (pace α n))

def hi (α w : ℚ) (n : ℕ) := packet α w n (min α (pace α n))

theorem pace_cast (α : ℚ) (n : ℕ) : (pace α n:ℝ) = rate α n := by
  rw [pace,rate]
  push_cast
  rfl

theorem cast_unit (ha : α ∈ Ioo (0:ℚ) 1) : (α:ℝ) ∈ Ioo (0:ℝ) 1 :=
  ⟨by exact_mod_cast ha.1,by exact_mod_cast ha.2⟩

def Represents (p : Packet) (v : ℝ) : Prop :=
  ∀ q : ℚ, ∃ c : ℝ, 0 < c ∧ (score p q:ℝ) = c*(v-q)

theorem represents (ha : 0 ≤ α) (hw : w ∈ Ioo (0:ℚ) 1)
    (ht : t ∈ Icc (0:ℚ) 1) (n : ℕ) :
    Represents (packet α w n t) (estimate α n t w) := by
  intro q
  have hp := packet_pos hw ht α n
  have hq : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  refine ⟨(packet α w n t).den*(q.den:ℝ),mul_pos hp hq,?_⟩
  rw [score,packet_sound ha hw ht n]
  push_cast
  rw [num]
  field_simp
  ring

theorem score_pair (ha : α ∈ Ioo (0:ℚ) 1) (hw : w ∈ Ioo (0:ℚ) 1) (n : ℕ) :
    Represents (lo α w n) (lowerFlux α n w) ∧ Represents (hi α w n) (upperFlux α n w) := by
  have h₁ := upper_rate_mem (cast_unit ha) n
  have h₂ := lower_rate_mem (cast_unit ha) n
  rw [← pace_cast] at h₁ h₂
  have ht : max α (pace α n) ∈ Icc (0:ℚ) 1 := ⟨by exact_mod_cast h₁.1,by exact_mod_cast h₁.2⟩
  have hl : min α (pace α n) ∈ Icc (0:ℚ) 1 := ⟨by exact_mod_cast h₂.1,by exact_mod_cast h₂.2⟩
  constructor
  · simpa only [Rat.cast_max,pace_cast] using represents ha.1.le hw ht n
  · simpa only [Rat.cast_min,pace_cast] using represents ha.1.le hw hl n

end Kasumi.Impact.CubicFlux.Certificate
#print axioms Kasumi.Impact.CubicFlux.Certificate.pace_cast
#print axioms Kasumi.Impact.CubicFlux.Certificate.cast_unit
#print axioms Kasumi.Impact.CubicFlux.Certificate.represents
#print axioms Kasumi.Impact.CubicFlux.Certificate.score_pair
